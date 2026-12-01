#!/usr/bin/env python3
"""
RH Omega Ingest v5.0.0 — ingestion automatique + validation croisée Lean / arXiv
autour de RH / GRH. Remplace la saisie manuelle du registre RH Omega v4.

Pipeline
--------
  1. DÉCOUVERTE   GitHub (search API) + dépôts semences (Mathlib en sparse-checkout,
                  PrimeNumberTheoremAnd) + arXiv (API Atom, requêtes RH/GRH/formalisation).
  2. ACQUISITION  git clone --depth 1 (épinglé au commit), sources LaTeX arXiv (e-print),
                  cache HTTP disque, throttling (arXiv : 3 s), mode --offline.
  3. EXTRACTION   Lean : déclarations, namespaces/open, énoncé vs preuve, hypothèses
                  RH/GRH (binder / prémisse / conclusion / ↔), trous (sorry, admit,
                  axiom, native_decide, extern), références → graphe `uses`.
                  LaTeX : environnements théorème, \\label, \\ref, \\cite→arXiv (bbl/bib),
                  macros blueprint \\lean{} \\leanok \\uses{}, hypothèse globale
                  « Throughout we assume GRH » héritée par chaque énoncé.
  4. GRAPHE       nœuds lean_decl / paper / claim ; arêtes uses, depends, cites,
                  formalizes, blueprint ; résolution de noms multi-dépôts.
  5. VALIDATION   propagation de contamination (sorry/axiom → tout ce qui en dépend),
                  RH homonyme (shadowing de Mathlib.RiemannHypothesis), axiomes qui
                  postulent RH, hypothèses cachées/vacuité, Prop déguisée en preuve,
                  \\leanok contredit par un sorry, décalage d'hypothèses papier↔Lean,
                  articles qui revendiquent RH / ¬RH, dépendance à un article retiré,
                  collisions de noms, cycles, matrice de couverture par thème (trous).
  6. NOYAU (opt.) `lake build` + `#print axioms` : la vérité vient du noyau Lean,
                  les heuristiques textuelles sont étiquetées comme telles.
  7. SORTIES      SQLite historisé (diff entre runs), report.md, findings.json,
                  graph.json, graph.graphml, omega_import.sh (brouillons pour v4).

Modèle de confiance : ce programme ne prouve rien et ne promeut rien. Il produit des
SIGNAUX. Tout statut de confiance reste une décision humaine dans RH Omega v4.
Python 3.10+, bibliothèque standard uniquement (git requis ; lake optionnel).
"""
from __future__ import annotations

import argparse
import bisect
import gzip
import hashlib
import io
import json
import os
import re
import shlex
import shutil
import sqlite3
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable, Optional

__version__ = "5.0.0"
CONTACT = os.environ.get("RH_CONTACT", "anonymous@example.org")
UA = f"rh-omega-ingest/{__version__} (+mailto:{CONTACT})"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
SEV = {"CRITICAL": 4, "HIGH": 3, "MEDIUM": 2, "LOW": 1, "INFO": 0}
HOLE_TAGS = frozenset({"hole:sorry", "hole:admit", "hole:axiom"})

# ---------------------------------------------------------------------------
# Sources par défaut
# ---------------------------------------------------------------------------
SEED_REPOS = [
    "leanprover-community/mathlib4",
    "AlexKontorovich/PrimeNumberTheoremAnd",
]
SPARSE = {  # dépôts géants : on n'aspire que le cœur analytique
    "leanprover-community/mathlib4": [
        "/Mathlib/NumberTheory/LSeries/", "/Mathlib/NumberTheory/Harmonic/",
        "/Mathlib/NumberTheory/EulerProduct/", "/Mathlib/NumberTheory/VonMangoldt.lean",
        "/Mathlib/NumberTheory/ModularForms/JacobiTheta/",
        "/Mathlib/NumberTheory/DirichletCharacter/", "/lean-toolchain", "/lakefile.lean",
    ],
}
MATHLIB_NAMES = {"leanprover-community/mathlib4"}
GITHUB_QUERIES = [
    '"riemann hypothesis" language:Lean', "riemann zeta language:Lean",
    "GRH language:Lean", "topic:riemann-hypothesis",
    '"L-function" language:Lean', "zeta zeros language:Lean",
]
ARXIV_QUERIES = [
    'abs:"Riemann hypothesis" AND (cat:math.NT OR cat:math.CV OR cat:math.LO OR cat:cs.LO)',
    'abs:"generalized Riemann hypothesis" OR abs:"generalised Riemann hypothesis"',
    '(abs:Lean OR abs:Mathlib OR abs:Isabelle OR abs:Coq OR abs:formalization) AND '
    '(abs:zeta OR abs:"L-function" OR abs:"prime number theorem")',
]

# ---------------------------------------------------------------------------
# Utilitaires
# ---------------------------------------------------------------------------

def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def sha(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8", "replace")).hexdigest()


def log(msg: str) -> None:
    print(f"[{datetime.now():%H:%M:%S}] {msg}", file=sys.stderr, flush=True)


def squash(s: str, n: int = 400) -> str:
    s = re.sub(r"\s+", " ", s).strip()
    return s if len(s) <= n else s[: n - 1] + "…"


def run_cmd(cmd: list[str], cwd: Optional[Path] = None, timeout: int = 600) -> tuple[int, str]:
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True,
                           timeout=timeout, env=env)
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired:
        return 124, f"timeout after {timeout}s: {' '.join(cmd)}"
    except FileNotFoundError as exc:
        return 127, str(exc)


# ---------------------------------------------------------------------------
# HTTP : cache disque, throttling par hôte, retries, mode hors-ligne
# ---------------------------------------------------------------------------

class Http:
    MIN_INTERVAL = {"export.arxiv.org": 3.1, "arxiv.org": 3.1, "api.github.com": 1.0}

    def __init__(self, cache_dir: Path, offline: bool = False):
        self.cache = cache_dir
        self.cache.mkdir(parents=True, exist_ok=True)
        self.offline = offline
        self._last: dict[str, float] = {}

    def get(self, url: str, headers: Optional[dict] = None, ttl: int = 86400,
            max_bytes: int = 60_000_000) -> Optional[bytes]:
        path = self.cache / sha(url)
        if path.exists() and (self.offline or time.time() - path.stat().st_mtime < ttl):
            return path.read_bytes()
        if self.offline:
            return None
        host = urllib.parse.urlparse(url).hostname or ""
        wait = self.MIN_INTERVAL.get(host, 0.3) - (time.time() - self._last.get(host, 0))
        if wait > 0:
            time.sleep(wait)
        hdrs = {"User-Agent": UA, **(headers or {})}
        for attempt in range(4):
            try:
                self._last[host] = time.time()
                req = urllib.request.Request(url, headers=hdrs)
                with urllib.request.urlopen(req, timeout=60) as r:
                    data = r.read(max_bytes + 1)
                if len(data) > max_bytes:
                    log(f"  trop volumineux, ignoré : {url}")
                    return None
                path.write_bytes(data)
                return data
            except urllib.error.HTTPError as exc:
                if exc.code in (403, 429, 500, 502, 503, 504) and attempt < 3:
                    time.sleep(5 * 2 ** attempt)
                    continue
                log(f"  HTTP {exc.code} : {url}")
                return None
            except (urllib.error.URLError, TimeoutError, OSError) as exc:
                if attempt < 3:
                    time.sleep(3 * 2 ** attempt)
                    continue
                log(f"  réseau : {exc} : {url}")
                return None
        return None


# ---------------------------------------------------------------------------
# Modèle de graphe
# ---------------------------------------------------------------------------

@dataclass
class Node:
    id: str
    kind: str                  # lean_decl | paper | claim
    label: str
    source: str                # repo "owner/name" ou "arxiv:ID"
    file: str = ""
    line: int = 0
    statement: str = ""
    tags: set = field(default_factory=set)
    meta: dict = field(default_factory=dict)


@dataclass
class Edge:
    src: str
    dst: str
    kind: str                  # uses | depends | cites | formalizes | blueprint
    evidence: str = ""


@dataclass
class Finding:
    severity: str
    code: str
    node: str
    message: str
    evidence: dict = field(default_factory=dict)

    @property
    def fp(self) -> str:
        return sha(f"{self.code}|{self.node}|{self.evidence.get('key', '')}")[:16]


class Graph:
    def __init__(self) -> None:
        self.nodes: dict[str, Node] = {}
        self.edges: list[Edge] = []
        self._ekeys: set = set()
        self.findings: list[Finding] = []
        self.sources: dict[str, dict] = {}

    def add(self, node: Node) -> Node:
        if node.id in self.nodes:  # collision intra-source : on désambiguïse
            node.id = f"{node.id}@{node.file}:{node.line}"
        self.nodes[node.id] = node
        return node

    def link(self, src: str, dst: str, kind: str, evidence: str = "") -> None:
        key = (src, dst, kind)
        if src != dst and key not in self._ekeys:
            self._ekeys.add(key)
            self.edges.append(Edge(src, dst, kind, evidence))

    def flag(self, severity: str, code: str, node: str, message: str, **ev: Any) -> None:
        self.findings.append(Finding(severity, code, node, message, ev))

    def of_kind(self, kind: str) -> list[Node]:
        return [n for n in self.nodes.values() if n.kind == kind]


# ---------------------------------------------------------------------------
# Découverte
# ---------------------------------------------------------------------------

def discover_github(http: Http, max_repos: int) -> list[str]:
    headers = {"Accept": "application/vnd.github+json"}
    if os.environ.get("GITHUB_TOKEN"):
        headers["Authorization"] = f"Bearer {os.environ['GITHUB_TOKEN']}"
    found: dict[str, int] = {}
    for q in GITHUB_QUERIES:
        url = ("https://api.github.com/search/repositories?"
               + urllib.parse.urlencode({"q": q, "sort": "updated", "per_page": 50}))
        data = http.get(url, headers=headers, ttl=6 * 3600)
        if not data:
            continue
        try:
            items = json.loads(data).get("items", [])
        except json.JSONDecodeError:
            continue
        for it in items:
            if it.get("fork") or it.get("size", 0) > 2_000_000:
                continue
            found[it["full_name"]] = it.get("stargazers_count", 0)
    ranked = sorted(found, key=lambda k: -found[k])[:max_repos]
    log(f"GitHub : {len(found)} dépôts candidats, {len(ranked)} retenus")
    return ranked


ATOM = {"a": "http://www.w3.org/2005/Atom", "x": "http://arxiv.org/schemas/atom"}


def parse_atom(xml: bytes) -> list[dict]:
    out = []
    try:
        root = ET.fromstring(xml)
    except ET.ParseError as exc:
        log(f"  Atom illisible : {exc}")
        return out
    for e in root.findall("a:entry", ATOM):
        raw_id = (e.findtext("a:id", "", ATOM) or "").rsplit("/abs/", 1)[-1]
        if not raw_id:
            continue
        base = re.sub(r"v\d+$", "", raw_id)
        out.append({
            "id": base, "version": raw_id,
            "title": squash(e.findtext("a:title", "", ATOM), 300),
            "abstract": squash(e.findtext("a:summary", "", ATOM), 4000),
            "authors": [a.findtext("a:name", "", ATOM) for a in e.findall("a:author", ATOM)],
            "published": e.findtext("a:published", "", ATOM),
            "updated": e.findtext("a:updated", "", ATOM),
            "comment": squash(e.findtext("x:comment", "", ATOM), 600),
            "journal_ref": squash(e.findtext("x:journal_ref", "", ATOM), 300),
            "doi": e.findtext("x:doi", "", ATOM),
            "categories": [c.get("term") for c in e.findall("a:category", ATOM)],
        })
    return out


def discover_arxiv(http: Http, max_papers: int) -> list[dict]:
    papers: dict[str, dict] = {}
    per_query = max(10, max_papers // len(ARXIV_QUERIES) + 1)
    for q in ARXIV_QUERIES:
        start = 0
        while start < per_query:
            n = min(100, per_query - start)
            url = ("https://export.arxiv.org/api/query?" + urllib.parse.urlencode({
                "search_query": q, "start": start, "max_results": n,
                "sortBy": "submittedDate", "sortOrder": "descending"}))
            data = http.get(url, ttl=12 * 3600)
            entries = parse_atom(data) if data else []
            for p in entries:
                papers.setdefault(p["id"], p)
            if len(entries) < n:
                break
            start += n
    log(f"arXiv : {len(papers)} articles")
    return list(papers.values())[:max_papers]


def fetch_arxiv_source(http: Http, arxiv_id: str) -> dict[str, str]:
    data = http.get(f"https://arxiv.org/e-print/{arxiv_id}", ttl=30 * 86400,
                    max_bytes=40_000_000)
    return unpack_source(data) if data else {}


def unpack_source(blob: bytes) -> dict[str, str]:
    """Décompresse une archive e-print EN MÉMOIRE (aucune extraction disque)."""
    files: dict[str, str] = {}
    try:
        with tarfile.open(fileobj=io.BytesIO(blob), mode="r:*") as tf:
            for m in tf.getmembers():
                if (m.isfile() and m.size < 5_000_000
                        and m.name.lower().endswith((".tex", ".bbl", ".bib", ".sty"))):
                    f = tf.extractfile(m)
                    if f:
                        files[m.name] = f.read().decode("utf-8", "replace")
        if files:
            return files
    except (tarfile.TarError, EOFError, OSError):
        pass
    try:
        raw = gzip.decompress(blob)
    except (OSError, EOFError):
        raw = blob
    if raw[:4] == b"%PDF":
        return {}
    text = raw.decode("utf-8", "replace")
    return {"main.tex": text} if "\\" in text[:20000] else {}


# ---------------------------------------------------------------------------
# Acquisition des dépôts
# ---------------------------------------------------------------------------

REPO_RE = re.compile(r"^(?:https?://github\.com/)?([\w.-]+)/([\w.-]+?)(?:\.git)?/?$")


def acquire_repo(spec: str, workdir: Path, offline: bool) -> Optional[tuple[str, Path]]:
    p = Path(spec).expanduser()
    if p.is_dir():
        return f"local/{p.resolve().name}", p.resolve()
    m = REPO_RE.match(spec.strip())
    if not m:
        log(f"  spécification de dépôt invalide : {spec}")
        return None
    name = f"{m.group(1)}/{m.group(2)}"
    dest = workdir / "repos" / m.group(1) / m.group(2)
    if offline:
        return (name, dest) if dest.is_dir() else None
    url = f"https://github.com/{name}.git"
    sparse = SPARSE.get(name)
    if (dest / ".git").is_dir():
        rc, out = run_cmd(["git", "fetch", "--depth", "1", "origin", "HEAD"], dest, 900)
        if rc == 0:
            run_cmd(["git", "reset", "--hard", "FETCH_HEAD"], dest)
        else:
            log(f"  fetch échoué ({name}), on garde la copie locale")
        return name, dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["git", "clone", "--depth", "1", "--single-branch"]
    if sparse:
        cmd += ["--filter=blob:none", "--sparse"]
    rc, out = run_cmd(cmd + [url, str(dest)], timeout=1800)
    if rc != 0:
        log(f"  clone échoué {name} : {squash(out, 200)}")
        shutil.rmtree(dest, ignore_errors=True)
        return None
    if sparse:
        run_cmd(["git", "sparse-checkout", "set", "--no-cone", *sparse], dest, 900)
    return name, dest


# ---------------------------------------------------------------------------
# Analyse Lean
# ---------------------------------------------------------------------------

def blank_comments_strings(text: str) -> str:
    """Remplace commentaires (imbriqués) et littéraux chaîne par des espaces,
    en conservant positions et sauts de ligne."""
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        c2 = text[i:i + 2]
        if depth:
            if c2 == "/-":
                depth += 1; out[i] = out[i + 1] = " "; i += 2; continue
            if c2 == "-/":
                depth -= 1; out[i] = out[i + 1] = " "; i += 2; continue
            if text[i] != "\n":
                out[i] = " "
            i += 1
            continue
        if c2 == "/-":
            depth = 1; out[i] = out[i + 1] = " "; i += 2; continue
        if c2 == "--":
            while i < n and text[i] != "\n":
                out[i] = " "; i += 1
            continue
        if text[i] == '"':
            out[i] = " "; i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out[i] = " "; i += 1
                if text[i] != "\n":
                    out[i] = " "
                i += 1
            if i < n:
                out[i] = " "
            i += 1
            continue
        i += 1
    return "".join(out)


MODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|public)\s+)*"
DECL_RE = re.compile(
    r"^[ \t]*(?P<attrs>(?:@\[[^\]]*\]\s*)*)" + MODS +
    r"(?P<kind>theorem|lemma|def|abbrev|instance|axiom|structure|class|inductive|opaque|example)\b"
    r"[ \t]*(?P<name>[^\s:({\[⦃]*)", re.M)
SCOPE_RE = re.compile(
    r"^[ \t]*(?:noncomputable\s+)?(namespace|section|end|open)\b[ \t]*([^\n]*)", re.M)
IDENT_RE = re.compile(r"(?<![\w.'@])@?([A-Za-z_\u0370-\u03ff][\w.'!?\u2080-\u2089]*)")
RH_TOK = re.compile(r"(?<![\w.])(?:_root_\.)?RiemannHypothesis\b")
GRH_TOK = re.compile(r"\b(?:Generali[sz]edRiemannHypothesis\w*|ExtendedRiemannHypothesis\w*|GRH\w*)\b")
PROOFISH = re.compile(r"(prove|proof|holds|true|solved|resolved|closed|dissol|final)", re.I)
LEAN_KEYWORDS = frozenset("""
theorem lemma def abbrev instance axiom structure class inductive opaque example fun by
have show from at with match let in if then else do return calc where deriving extends
Type Prop Sort sorry admit exact intro intros apply rw simp simpa omega decide rfl
norm_num linarith nlinarith positivity ring field_simp refine constructor cases rcases
obtain use exists induction this true false True False and or not
""".split())


def bracket_scan(s: str):
    depth = 0
    for i, ch in enumerate(s):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        yield i, ch, depth


def split_decl(body: str) -> tuple[str, str]:
    for i, ch, d in bracket_scan(body):
        if d == 0 and body.startswith(":=", i):
            return body[:i], body[i + 2:]
        if d == 0 and re.match(r"\s(where|\|)\s", body[i:i + 8]) and ch.isspace():
            return body[:i], body[i:]
    return body, ""


def split_binders(sig: str) -> tuple[str, str]:
    for i, ch, d in bracket_scan(sig):
        if d == 0 and ch == ":":
            return sig[:i], sig[i + 1:]
    return sig, ""


def top_arrow_split(t: str) -> list[str]:
    parts, last = [], 0
    for i, ch, d in bracket_scan(t):
        if d == 0 and (ch == "→" or t.startswith("->", i)):
            parts.append(t[last:i])
            last = i + (1 if ch == "→" else 2)
    parts.append(t[last:])
    return parts


def classify_hyps(kind: str, binders: str, typ: str) -> set[str]:
    tags: set[str] = set()
    segs = top_arrow_split(typ)
    concl, premises = segs[-1].strip(), " ".join(segs[:-1]) + " " + binders
    bare = concl.strip("() ")
    if re.fullmatch(r"(?:_root_\.)?RiemannHypothesis", bare):
        tags.add("concludes:RH")
    elif re.fullmatch(r"¬\s*\(?\s*(?:_root_\.)?RiemannHypothesis\s*\)?", bare):
        tags.add("concludes:notRH")
    elif RH_TOK.search(concl) and "↔" in concl:
        tags.add("equiv:RH")
    if GRH_TOK.fullmatch(bare.split()[0] if bare else "") and len(bare.split()) <= 2:
        tags.add("concludes:GRH")
    elif GRH_TOK.search(concl) and "↔" in concl:
        tags.add("equiv:GRH")
    for tok, lab in ((RH_TOK, "RH"), (GRH_TOK, "GRH")):
        if tok.search(premises):
            tags.add(f"assumes:{lab}")
    if kind in ("def", "abbrev") and typ.strip() == "Prop":
        tags.add("prop_def")
    if re.search(r":\s*False\b|:\s*\(?\s*0\s*=\s*1\b", binders + " " + " ".join(segs[:-1])):
        tags.add("vacuous_hyp")
    return tags


def parse_lean_file(repo: str, root: Path, path: Path, g: Graph, commit: str) -> int:
    try:
        raw = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return 0
    clean = blank_comments_strings(raw)
    rel = path.relative_to(root).as_posix()
    module = rel[:-5].replace("/", ".")
    line_starts = [0] + [m.end() for m in re.finditer("\n", raw)]
    events = [(m.start(), "scope", m) for m in SCOPE_RE.finditer(clean)]
    events += [(m.start(), "decl", m) for m in DECL_RE.finditer(clean)]
    events.sort(key=lambda e: e[0])
    stack: list[list] = []
    file_opens: list[str] = []
    count = 0
    for k, (pos, typ, m) in enumerate(events):
        end = events[k + 1][0] if k + 1 < len(events) else len(clean)
        if typ == "scope":
            kw, arg = m.group(1), m.group(2).strip()
            if kw in ("namespace", "section"):
                stack.append([kw, arg.split()[0] if arg else "", []])
            elif kw == "end":
                if stack:
                    stack.pop()
            elif kw == "open":
                names = [t for t in re.split(r"[\s()]+", arg)
                         if t and t not in ("in", "hiding", "renaming", "scoped", "→")]
                (stack[-1][2] if stack else file_opens).extend(names)
            continue
        kind, name = m.group("kind"), (m.group("name") or "").strip()
        ns = ".".join(f[1] for f in stack if f[0] == "namespace" and f[1])
        line = bisect.bisect_right(line_starts, pos)
        if not name or kind in ("example",) or name.startswith("["):
            name = f"_anon_{kind}_L{line}"
        full = name[7:] if name.startswith("_root_.") else (f"{ns}.{name}" if ns else name)
        body = clean[m.end():end]
        sig, proof = split_decl(body)
        binders, ty = split_binders(sig)
        tags = classify_hyps(kind, binders, ty)
        tags.add(f"kind:{kind}")
        if kind == "axiom":
            tags.add("hole:axiom")
        for pat, tag in ((r"\bsorry\b", "hole:sorry"), (r"\badmit\b", "hole:admit"),
                         (r"\bnative_decide\b", "trust:native_decide")):
            if re.search(pat, body):
                tags.add(tag)
        attrs = m.group("attrs") or ""
        if "extern" in attrs or "implemented_by" in attrs:
            tags.add("trust:extern")
        refs = sorted({r for r in IDENT_RE.findall(sig + " " + proof)
                       if r not in LEAN_KEYWORDS and len(r) > 1})
        scopes = [f[1] for f in stack if f[0] == "namespace" and f[1]]
        prefixes = [".".join(scopes[:i]) for i in range(len(scopes), 0, -1)]
        opens = file_opens + [o for f in stack for o in f[2]]
        g.add(Node(
            id=f"lean:{repo}:{full}", kind="lean_decl", label=full, source=repo,
            file=rel, line=line, statement=squash(f"{kind} {name}{sig}", 600), tags=tags,
            meta={"repo": repo, "module": module, "kind": kind, "fullname": full,
                  "short": full.rsplit(".", 1)[-1], "commit": commit,
                  "fp": sha(re.sub(r"\s+", " ", ty.strip()))[:16],
                  "type": squash(ty, 300), "binders": squash(binders, 300),
                  "_refs": refs, "_prefixes": prefixes, "_opens": opens}))
        count += 1
    return count


ARXIV_ID_RE = re.compile(r"(?:arXiv[:\s/]*|arxiv\.org/(?:abs|pdf)/)(\d{4}\.\d{4,5})", re.I)
GH_URL_RE = re.compile(r"github\.com/([\w.-]+)/([\w-]+(?:\.[\w-]+)*)", re.I)
SKIP_DIRS = {".git", ".lake", "lake-packages", "build", "node_modules", ".rh_probe"}


def ingest_repo(repo: str, root: Path, g: Graph) -> None:
    rc, out = run_cmd(["git", "rev-parse", "HEAD"], root, 30)
    commit = out.strip() if rc == 0 else "unversioned"
    if (root / "Mathlib").is_dir() and ((root / "Mathlib.lean").exists() or repo.endswith("mathlib4")):
        MATHLIB_NAMES.add(repo)  # checkout local de Mathlib : référence, pas homonyme
    files = [p for p in root.rglob("*.lean")
             if not SKIP_DIRS & set(p.relative_to(root).parts) and p.stat().st_size < 3_000_000
             and p.name != "lakefile.lean"]
    n_decl = sum(parse_lean_file(repo, root, p, g, commit) for p in files[:20000])
    toolchain = (root / "lean-toolchain").read_text().strip() if (root / "lean-toolchain").exists() else ""
    has_lake = any((root / f).exists() for f in ("lakefile.lean", "lakefile.toml"))
    lean3 = sum(1 for p in files[:500]
                if re.search(r"^import\s+(data|tactic|analysis)\.|:=\s*begin\b",
                             p.read_text(errors="replace"), re.M))
    side = ""
    for f in ("README.md", "README.org", "README", "blueprint/src/content.tex"):
        if (root / f).exists():
            side += (root / f).read_text(errors="replace")[:200000]
    for p in files[:2000]:
        side += "\n".join(re.findall(r"/-[-!]?(.*?)-/", p.read_text(errors="replace")[:50000], re.S))
    g.sources[repo] = {
        "kind": "lean_repo", "path": str(root), "commit": commit, "toolchain": toolchain,
        "lakefile": has_lake, "lean_files": len(files), "decls": n_decl,
        "lean3_files": lean3, "arxiv_refs": sorted(set(ARXIV_ID_RE.findall(side))),
        "is_mathlib": repo in MATHLIB_NAMES,
    }
    log(f"  {repo} : {len(files)} fichiers, {n_decl} déclarations @ {commit[:10]}")


def resolve_lean_edges(g: Graph) -> None:
    index: dict[str, list[str]] = defaultdict(list)
    for n in g.of_kind("lean_decl"):
        index[n.meta["fullname"]].append(n.id)

    def pick(cands: list[str], repo: str) -> str:
        for c in cands:
            if g.nodes[c].source == repo:
                return c
        for c in cands:
            if g.nodes[c].source in MATHLIB_NAMES:
                return c
        return cands[0]

    for n in g.of_kind("lean_decl"):
        pre, opens = n.meta.pop("_prefixes"), n.meta.pop("_opens")
        for ref in n.meta.pop("_refs"):
            ref = ref.lstrip("@")
            rooted = ref.startswith("_root_.")
            ref = ref[7:] if rooted else ref
            target = None
            for attempt in (ref, ref.rsplit(".", 1)[0] if "." in ref else None):
                if not attempt:
                    continue
                # Lean 4 : namespace le plus interne d'abord, puis racine, puis `open`
                order = [attempt] if rooted else \
                    [f"{p}.{attempt}" for p in pre] + [attempt] + [f"{o}.{attempt}" for o in opens]
                for cand in order:
                    if cand in index:
                        target = pick(index[cand], n.source)
                        break
                if target:
                    break
            if target and target != n.id:
                g.link(n.id, target, "uses")


# ---------------------------------------------------------------------------
# Noyau Lean (optionnel) : #print axioms
# ---------------------------------------------------------------------------

AX_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]|'([^']+)' does not depend on any axioms")


def kernel_probe(g: Graph, repo: str, root: Path, timeout: int, max_targets: int = 300) -> None:
    if not shutil.which("lake"):
        log("  lake introuvable : vérification noyau ignorée")
        return
    targets = [n for n in g.of_kind("lean_decl") if n.source == repo and (
        n.tags & {"concludes:RH", "concludes:notRH", "equiv:RH", "assumes:RH", "assumes:GRH",
                  "concludes:GRH", "equiv:GRH", "blueprint:target"}
        or n.tags & HOLE_TAGS) and not n.label.startswith("_anon")][:max_targets]
    if not targets:
        return
    log(f"  noyau : lake build {repo} …")
    if (root / "lake-manifest.json").exists() and "mathlib" in (root / "lake-manifest.json").read_text():
        run_cmd(["lake", "exe", "cache", "get"], root, timeout)
    rc, out = run_cmd(["lake", "build"], root, timeout)
    g.sources[repo]["build_ok"] = rc == 0
    if rc != 0:
        g.flag("HIGH", "BUILD_FAILED", f"repo:{repo}",
               "`lake build` échoue : aucune déclaration de ce dépôt n'est vérifiée par le noyau.",
               log=squash(out[-1500:], 1500))
        return
    probe = root / ".rh_probe.lean"
    mods = sorted({n.meta["module"] for n in targets})
    probe.write_text("\n".join(f"import {m}" for m in mods) + "\n\n" +
                     "\n".join(f"#print axioms {n.meta['fullname']}" for n in targets) + "\n")
    rc, out = run_cmd(["lake", "env", "lean", probe.name], root, timeout)
    probe.unlink(missing_ok=True)
    by_name = {n.meta["fullname"]: n for n in targets}
    for m in AX_RE.finditer(out):
        name = m.group(1) or m.group(3)
        axioms = [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
        node = by_name.get(name)
        if not node:
            continue
        node.meta["kernel_axioms"] = axioms
        node.tags.add("kernel:checked")
        if "sorryAx" in axioms:
            node.tags.add("kernel:sorry")
        extra = [a for a in axioms if a not in STANDARD_AXIOMS and a != "sorryAx"]
        if extra:
            node.tags.add("kernel:custom_axioms")
            node.meta["custom_axioms"] = extra
        if not extra and "sorryAx" not in axioms:
            node.tags.add("kernel:clean")
    g.sources[repo]["kernel_checked"] = sum("kernel:checked" in n.tags for n in targets)


# ---------------------------------------------------------------------------
# Analyse des articles (résumé + source LaTeX)
# ---------------------------------------------------------------------------

I = re.I
P_PROOF = re.compile(r"\b(?:we|i|this (?:paper|note|article|work|manuscript))\s+(?:\w+\s+){0,3}?"
                     r"(?:prove|proves|establish|establishes|present|presents|give|gives|"
                     r"complete|completes|obtain|resolve|resolves|settle|settles)\s+"
                     r"(?:a\s+|the\s+|an?\s+\w+\s+|our\s+)?(?:\w+\s+)?(?:proof\s+of\s+|resolution\s+of\s+)?"
                     r"(?:the\s+)?riemann\s+hypothesis(?!\s+for\b)", I)
P_TITLE_PROOF = re.compile(r"(?:^|:\s*)(?:a|the|an?\s+\w+)?\s*(?:proof|resolution|solution)\s+of\s+"
                           r"the\s+riemann\s+hypothesis(?!\s+for\b)", I)
P_DISPROOF = re.compile(r"(?:counter-?example\s+to|disproo?f\s+of|disprov\w*|refut\w*)\s+"
                        r"(?:the\s+)?riemann\s+hypothesis|riemann\s+hypothesis\s+(?:is|to\s+be)\s+false", I)
P_GUARD = re.compile(r"(assum|under|condition|\bif\b|equivalen|generali[sz]|implies|toward|"
                     r"approach|partial|analog|attempt|strategy|program)", I)
P_ASSUME_RH = re.compile(r"(?:assum\w*|under|conditional(?:ly)?\s+on|if|on)\s+(?:the\s+)?"
                         r"(?:truth\s+of\s+(?:the\s+)?)?(?:riemann\s+hypothesis|\bRH\b|\\RH\b)", I)
P_ASSUME_GRH = re.compile(r"(?:assum\w*|under|conditional(?:ly)?\s+on|if|on)\s+(?:the\s+|a\s+)?"
                          r"(?:truth\s+of\s+(?:the\s+)?)?(?:generali[sz]ed\s+riemann\s+hypothesis|"
                          r"extended\s+riemann\s+hypothesis|\bGRH\b|\bERH\b|\\GRH\b)", I)
P_EQUIV = re.compile(r"equivalent\s+(?:formulation\s+)?(?:to|of|with)\s+(?:the\s+)?(?:generali[sz]ed\s+)?"
                     r"riemann\s+hypothesis|riemann\s+hypothesis\s+(?:is\s+true|holds)\s+if\s+and\s+only\s+if|"
                     r"criterion\s+for\s+the\s+riemann\s+hypothesis", I)
P_UNCOND = re.compile(r"\bunconditional(?:ly)?\b|without\s+assuming", I)
P_FORMAL = re.compile(r"\b(?:lean\s*4?|mathlib|isabelle|coq|rocq|formali[sz]\w*|proof\s+assistant|"
                      r"machine[- ]checked|kernel[- ]checked)\b", I)
P_WITHDRAWN = re.compile(r"\b(withdrawn|retracted|retraction|fatal\s+(?:error|flaw)|"
                         r"error\s+in\s+the\s+proof|gap\s+in\s+the\s+proof)\b", I)
P_GLOBAL = re.compile(r"(?:throughout|in\s+this\s+(?:paper|section|article)|unless\s+otherwise\s+"
                      r"(?:stated|specified)|we\s+(?:will\s+)?assume)[^.]{0,140}?"
                      r"(generali[sz]ed\s+riemann\s+hypothesis|\bGRH\b|\\GRH\b|riemann\s+hypothesis|\bRH\b|\\RH\b)", I)


def text_tags(text: str) -> set[str]:
    t: set[str] = set()
    if P_DISPROOF.search(text):
        t.add("claims:RH_disproof")
    for m in P_PROOF.finditer(text):
        window = text[max(0, m.start() - 80):m.start()] + m.group(0)
        if not P_GUARD.search(window) and not re.search(r"counter|disproo?f|refut", m.group(0), I):
            t.add("claims:RH_proof")
    if P_ASSUME_GRH.search(text):
        t.add("assumes:GRH")
    if P_ASSUME_RH.search(P_ASSUME_GRH.sub(" ", text)):
        t.add("assumes:RH")
    if P_EQUIV.search(text):
        t.add("equiv:RH")
    if P_UNCOND.search(text):
        t.add("unconditional")
    if P_FORMAL.search(text):
        t.add("formal")
    if re.search(r"riemann\s+hypothesis\s+for\s+(?:curves|function\s+fields|varieties|"
                 r"finite\s+fields|graphs|\w+\s+zeta)", text, I):
        t.add("analogue")
    return t


def ingest_paper(p: dict, g: Graph) -> Node:
    text = f"{p['title']}. {p['abstract']} {p.get('comment', '')}"
    tags = text_tags(f"{p['title']}. {p['abstract']}")
    if P_TITLE_PROOF.search(p["title"]) and not P_GUARD.search(p["title"]):
        tags.add("claims:RH_proof")
    if P_WITHDRAWN.search(p.get("comment", "")):
        tags.add("withdrawn")
    if p.get("journal_ref") or p.get("doi"):
        tags.add("published")
    node = g.add(Node(
        id=f"arxiv:{p['id']}", kind="paper", label=p["title"], source=f"arxiv:{p['id']}",
        statement=squash(p["abstract"], 700), tags=tags,
        meta={k: p.get(k) for k in ("version", "authors", "published", "updated",
                                    "comment", "journal_ref", "doi", "categories")}
             | {"github": sorted({f"{a}/{b}".removesuffix(".git") for a, b in GH_URL_RE.findall(text)}),
                "arxiv_refs": sorted(set(ARXIV_ID_RE.findall(text)))}))
    g.sources[node.id] = {"kind": "arxiv", "version": p.get("version"), "title": p["title"]}
    return node


THM_ENVS = {"theorem", "thm", "lemma", "lem", "proposition", "prop", "corollary", "cor",
            "conjecture", "conj", "claim", "hypothesis", "maintheorem", "mainthm"}
THM_WORDS = re.compile(r"theorem|lemma|proposition|corollary|conjecture|claim|hypothesis|th[ée]or[èe]me|lemme", I)


def ingest_tex(paper: Node, files: dict[str, str], g: Graph) -> None:
    tex = "\n".join(re.sub(r"(?<!\\)%.*", "", v) for k, v in sorted(
        files.items(), key=lambda kv: ("\\documentclass" not in kv[1], kv[0])) if k.endswith(".tex"))
    bib: dict[str, str] = {}
    for k, v in files.items():
        if k.endswith((".bbl", ".tex")):
            for m in re.finditer(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", v, re.S):
                a = ARXIV_ID_RE.search(m.group(2)) or re.search(r"\b(\d{4}\.\d{4,5})\b", m.group(2))
                if a:
                    bib[m.group(1).strip()] = a.group(1)
        elif k.endswith(".bib"):
            for m in re.finditer(r"@\w+\s*\{\s*([^,\s]+)\s*,(.*?)\n\s*\}", v, re.S):
                a = re.search(r"(?:eprint|arxiv)\s*=\s*[{\"]\s*(?:arXiv:)?(\d{4}\.\d{4,5})", m.group(2), I) \
                    or ARXIV_ID_RE.search(m.group(2))
                if a:
                    bib[m.group(1)] = a.group(1)
    envs = set(THM_ENVS)
    for m in re.finditer(r"\\newtheorem\*?\{(\w+)\}(?:\[\w+\])?\{([^}]*)\}", tex):
        if THM_WORDS.search(m.group(2)):
            envs.add(m.group(1))
    env_re = re.compile(r"\\begin\{(" + "|".join(sorted(map(re.escape, envs))) +
                        r")\*?\}(\[[^\]]*\])?(.*?)\\end\{\1\*?\}", re.S)
    glob = P_GLOBAL.search(re.sub(env_re, " ", tex))
    inherited = set()
    if glob:
        inherited.add("assumes:GRH" if re.search(r"G|generali|extended", glob.group(1), I) else "assumes:RH")
        paper.tags |= {f"global_{t}" for t in inherited}
    claims: list[tuple[int, Node]] = []
    for i, m in enumerate(env_re.finditer(tex)):
        opt, body = (m.group(2) or "").strip("[]"), m.group(3)
        lm = re.search(r"\\label\{([^}]+)\}", body)
        label = lm.group(1) if lm else None
        cid = f"{paper.id}#{label or f'{m.group(1)}{i + 1}'}"
        tags = text_tags(opt + " " + body)
        if re.search(r"\\(?:G)?RH\b|\((?:G)?RH\)", opt + body):
            tags.add("assumes:GRH" if re.search(r"\\GRH|\(GRH\)", opt + body) else "assumes:RH")
        if re.fullmatch(r"\W*(?:the\s+)?riemann\s+hypothesis\s+(?:is\s+true|holds)\W*",
                        re.sub(r"\\label\{[^}]*\}", "", body).strip(), I) and m.group(1) not in ("conjecture", "conj", "hypothesis"):
            tags.add("claims:RH_proof")
        if m.group(1) in ("conjecture", "conj", "hypothesis"):
            tags.add("conjecture")
        if not tags & {"assumes:RH", "assumes:GRH", "unconditional"} and inherited:
            tags |= {f"{t}" for t in inherited} | {"inherited_hyp"}
        lean = [x.strip() for grp in re.findall(r"\\lean\{([^}]*)\}", body) for x in grp.split(",") if x.strip()]
        if lean:
            tags.add("blueprint")
        if "\\leanok" in body:
            tags.add("leanok")
        node = g.add(Node(id=cid, kind="claim", label=f"{m.group(1)} {label or i + 1}"
                          + (f" [{squash(opt, 60)}]" if opt else ""), source=paper.id,
                          statement=squash(re.sub(r"\\(label|lean|uses)\{[^}]*\}|\\leanok", "", body), 600),
                          tags=tags, meta={"env": m.group(1), "label": label, "lean": lean,
                                           "uses": [x.strip() for grp in re.findall(r"\\uses\{([^}]*)\}", body)
                                                    for x in grp.split(",") if x.strip()],
                                           "pos": m.start(), "end": m.end()}))
        g.link(node.id, paper.id, "depends", "énoncé de l'article")
        claims.append((m.start(), node))
    by_label = {n.meta["label"]: n for _, n in claims if n.meta["label"]}
    starts = [s for s, _ in claims]
    for pm in re.finditer(r"\\begin\{proof\}(\[[^\]]*\])?(.*?)\\end\{proof\}", tex, re.S):
        idx = bisect.bisect_right(starts, pm.start()) - 1
        if idx < 0:
            continue
        owner = claims[idx][1]
        ptxt = (pm.group(1) or "") + pm.group(2)
        refs = re.findall(r"\\(?:c?ref|Cref|autoref|uses)\{([^}]*)\}", ptxt)
        for grp in refs:
            for lab in grp.split(","):
                if lab.strip() in by_label:
                    g.link(owner.id, by_label[lab.strip()].id, "depends", "\\ref dans la preuve")
        for grp in re.findall(r"\\cite[tp]?\*?(?:\[[^\]]*\])*\{([^}]*)\}", ptxt):
            for key in grp.split(","):
                if key.strip() in bib:
                    owner.meta.setdefault("cites", []).append(bib[key.strip()])
                    g.link(owner.id, f"arxiv:{bib[key.strip()]}", "cites", f"\\cite{{{key.strip()}}}")
        if "\\leanok" in ptxt:
            owner.tags.add("leanok")
    for _, n in claims:
        for lab in n.meta["uses"]:
            if lab in by_label:
                g.link(n.id, by_label[lab].id, "depends", "\\uses (blueprint)")
    paper.meta["claims"] = len(claims)
    paper.meta["bib_arxiv"] = sorted(set(bib.values()))
    paper.meta["github"] = sorted(set(paper.meta["github"]) |
                                  {f"{a}/{b}".removesuffix(".git") for a, b in GH_URL_RE.findall(tex)})


# ---------------------------------------------------------------------------
# Validation croisée
# ---------------------------------------------------------------------------

TOPICS = {  # thème : (motif texte, motif nom Lean)
    "zero_free_region": (r"zero[- ]free\s+region", r"[Zz]ero_?[Ff]ree|zeroFree"),
    "prime_number_theorem": (r"prime\s+number\s+theorem|\bPNT\b", r"PNT|PrimeNumberTheorem|chebyshev|Chebyshev"),
    "explicit_formula": (r"explicit\s+formula", r"[Ee]xplicit[Ff]ormula|explicit_formula"),
    "primes_in_AP": (r"arithmetic\s+progression|dirichlet'?s\s+theorem", r"Dirichlet|PrimesInAP|primesInAP"),
    "critical_line_zeros": (r"critical\s+line|proportion\s+of\s+(?:the\s+)?zeros", r"[Cc]ritical[Ll]ine|critical_line"),
    "lindelof": (r"lindel[öo]f", r"[Ll]indel[oö]f"),
    "mertens_moebius": (r"mertens|m[öo]bius", r"[Mm]ertens|[Mm]oebius|[Mm]obius|ArithmeticFunction\.moebius"),
    "robin_criterion": (r"robin'?s?\s+(?:inequality|criterion)|sigma\(n\)\s*<", r"[Rr]obin"),
    "li_criterion": (r"\bli'?s\s+criterion|keiper", r"[Ll]iCriterion|li_criterion|Keiper"),
    "de_bruijn_newman": (r"de\s+bruijn[- ]newman", r"[Dd]e[Bb]ruijn|deBruijnNewman"),
    "nyman_beurling": (r"nyman|beurling", r"[Nn]yman|[Bb]eurling"),
    "siegel_zero": (r"siegel\s+zero|exceptional\s+zero|landau[- ]siegel", r"[Ss]iegel|[Ee]xceptional[Zz]ero"),
    "class_number": (r"class\s+number", r"[Cc]lass[Nn]umber|classNumber"),
    "prime_gaps": (r"prime\s+gaps?|gaps?\s+between\s+primes|cram[ée]r", r"[Pp]rime[Gg]ap|primeGap|Cramer"),
    "goldbach": (r"goldbach", r"[Gg]oldbach"),
    "chebotarev": (r"chebotarev", r"[Cc]hebotarev"),
    "artin_primitive_root": (r"artin'?s?\s+(?:primitive\s+root\s+)?conjecture|primitive\s+roots?", r"[Aa]rtin|[Pp]rimitiveRoot"),
    "primality_testing": (r"miller[- ]rabin|primality\s+test|least\s+quadratic\s+non-?residue", r"[Mm]illerRabin|[Pp]rimality|NonResidue"),
    "functional_equation": (r"functional\s+equation", r"[Ff]unctional[Ee]quation|completedRiemannZeta"),
}
CONTRADICTION_RULES = [  # extensible via --rules FILE (liste JSON de mêmes objets)
    {"code": "CONTRADICTS_RODGERS_TAO", "severity": "HIGH",
     "pattern": r"(?:de\s+bruijn[- ]newman\s+constant[^.]{0,80}(?:is\s+)?negative|\\Lambda\s*<\s*0|Λ\s*<\s*0)",
     "reason": "Rodgers–Tao (Forum Math. Pi, 2020) : Λ ≥ 0. Une affirmation Λ < 0 contredit un théorème publié."},
]


def propagate_taint(g: Graph) -> dict[str, Optional[str]]:
    rev: dict[str, list[str]] = defaultdict(list)
    for e in g.edges:
        if e.kind == "uses":
            rev[e.dst].append(e.src)
    holes = [n.id for n in g.of_kind("lean_decl")
             if (n.tags & HOLE_TAGS and "kernel:clean" not in n.tags) or "kernel:sorry" in n.tags]
    parent: dict[str, Optional[str]] = {h: None for h in holes}
    dq = deque(holes)
    while dq:
        x = dq.popleft()
        for y in rev[x]:
            if y not in parent:
                parent[y] = x
                dq.append(y)
    for nid in parent:
        node = g.nodes[nid]
        if parent[nid] is not None and "kernel:clean" not in node.tags:
            node.tags.add("tainted")
    return parent


def chain(parent: dict, nid: str, limit: int = 12) -> list[str]:
    out = [nid]
    while parent.get(out[-1]) and len(out) < limit:
        out.append(parent[out[-1]])
    return out


def tarjan_scc(nodes: Iterable[str], adj: dict[str, list[str]]) -> list[list[str]]:
    idx, low, on, st, out, c = {}, {}, set(), [], [], [0]
    for root in nodes:
        if root in idx:
            continue
        work = [(root, iter(adj.get(root, ())))]
        idx[root] = low[root] = c[0]; c[0] += 1; st.append(root); on.add(root)
        while work:
            v, it = work[-1]
            for w in it:
                if w not in idx:
                    idx[w] = low[w] = c[0]; c[0] += 1; st.append(w); on.add(w)
                    work.append((w, iter(adj.get(w, ()))))
                    break
                if w in on:
                    low[v] = min(low[v], idx[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == idx[v]:
                    comp = []
                    while True:
                        w = st.pop(); on.discard(w); comp.append(w)
                        if w == v:
                            break
                    if len(comp) > 1:
                        out.append(comp)
    return out


def validate(g: Graph, rules: list[dict]) -> dict:
    lean = g.of_kind("lean_decl")
    papers = g.of_kind("paper")
    claims = g.of_kind("claim")
    parent = propagate_taint(g)

    # --- dépôts -----------------------------------------------------------
    for repo, s in g.sources.items():
        if s["kind"] != "lean_repo" or s["is_mathlib"]:
            continue
        if s["lean3_files"]:
            g.flag("MEDIUM", "LEAN3_SYNTAX", f"repo:{repo}",
                   f"{s['lean3_files']} fichier(s) en syntaxe Lean 3 : non compilables en Lean 4, "
                   "toute « preuve » qu'ils contiennent n'est vérifiée par aucun noyau.")
        if not s["lakefile"] and s["lean_files"]:
            g.flag("MEDIUM", "NO_LAKEFILE", f"repo:{repo}",
                   "Pas de lakefile : `lake build` ne peut rien vérifier (cf. dépôts « zéro sorry » vides).")
        if s["toolchain"] and re.search(r"v4\.(\d+)", s["toolchain"]) and \
                int(re.search(r"v4\.(\d+)", s["toolchain"]).group(1)) < 9:
            g.flag("LOW", "OLD_TOOLCHAIN", f"repo:{repo}",
                   f"Toolchain ancienne ({s['toolchain']}) : bugs de noyau/élaborateur corrigés depuis.")

    # --- déclarations Lean -------------------------------------------------
    shadows = {n.id for n in lean if n.meta["short"] == "RiemannHypothesis"
               and n.source not in MATHLIB_NAMES and n.meta["kind"] != "theorem"}
    uses_shadow = {e.src: e.dst for e in g.edges if e.kind == "uses" and e.dst in shadows}
    by_name: dict[str, list[Node]] = defaultdict(list)
    for n in lean:
        by_name[n.meta["fullname"]].append(n)
        t, repo_is_ml = n.tags, n.source in MATHLIB_NAMES
        if n.meta["short"] == "RiemannHypothesis" and not repo_is_ml and n.meta["kind"] in ("def", "abbrev", "axiom", "opaque", "structure", "class", "inductive"):
            vac = "riemannZeta" not in n.statement and "zeta" not in n.statement.lower()
            g.flag("CRITICAL", "SHADOW_RH", n.id,
                   "Définition locale de `RiemannHypothesis` qui masque celle de Mathlib : toute « preuve » "
                   "de RH dans ce dépôt porte sur un homonyme." + (" L'énoncé ne mentionne même pas ζ." if vac else ""),
                   statement=n.statement)
        if n.meta["kind"] == "axiom" and not repo_is_ml:
            crit = bool(t & {"concludes:RH", "concludes:GRH", "equiv:RH"}) or \
                re.search(r"riemannZeta|zeta|RiemannHypothesis|\.re\s*=\s*1\s*/\s*2", n.statement)
            g.flag("CRITICAL" if crit else "HIGH", "CUSTOM_AXIOM", n.id,
                   ("Axiome qui postule RH, un équivalent, ou une propriété des zéros de ζ."
                    if crit else "Axiome personnalisé : tout ce qui en dépend est conditionnel à lui."),
                   statement=n.statement)
        if t & {"concludes:RH", "concludes:notRH"} and n.meta["kind"] != "axiom":
            what = "RH" if "concludes:RH" in t else "¬RH"
            hyps = n.meta["binders"].strip()
            if n.id in uses_shadow:
                g.flag("CRITICAL", "PROVES_HOMONYM", n.id,
                       f"Conclut `RiemannHypothesis`, mais le nom se résout vers la redéfinition locale "
                       f"`{g.nodes[uses_shadow[n.id]].label}`, pas vers Mathlib : ce n'est pas RH.",
                       target=uses_shadow[n.id])
            elif "kernel:clean" in t:
                g.flag("CRITICAL", "KERNEL_CLEAN_RH_CLAIM", n.id,
                       f"Le noyau accepte une preuve de {what} avec axiomes standards uniquement. Escalade : "
                       "vérifier absence d'homonyme, hypothèses, version Lean, rejouer avec lean4checker/nanoda.",
                       axioms=n.meta.get("kernel_axioms"), binders=hyps)
            elif t & HOLE_TAGS or "kernel:sorry" in t:
                g.flag("LOW", "RH_STUB", n.id, f"Énoncé de {what} avec `sorry` : trou déclaré honnêtement.")
            elif "tainted" in t:
                g.flag("HIGH", "RH_CLAIM_RESTS_ON_HOLE", n.id,
                       f"« Preuve » de {what} qui repose transitivement sur un trou.",
                       path=chain(parent, n.id))
            else:
                g.flag("HIGH", "RH_CLAIM_UNVERIFIED", n.id,
                       f"Déclaration qui conclut {what} sans trou visible : revendication extraordinaire, "
                       "relancer avec --kernel.", binders=hyps)
            if hyps and re.search(r"[\[(]\s*\w*\s*:", hyps):
                g.flag("HIGH", "HIDDEN_HYPOTHESIS", n.id,
                       f"Conclut {what} sous hypothèses explicites : vérifier qu'elles ne sont ni équivalentes "
                       "à la conclusion ni contradictoires (vacuité).", binders=hyps, key="hyp")
        if "vacuous_hyp" in t:
            g.flag("MEDIUM", "VACUOUS_HYP", n.id, "Hypothèse False / 0 = 1 : l'énoncé est trivialement vrai.")
        if "prop_def" in t and not repo_is_ml and (PROOFISH.search(n.meta["short"])
                                                  or RH_TOK.search(n.statement) and PROOFISH.search(n.label)):
            g.flag("MEDIUM", "PROP_AS_PROOF", n.id,
                   "`def … : Prop` nommée comme une preuve : définir une proposition n'en prouve aucune.")
        if "kernel:custom_axioms" in t:
            g.flag("HIGH", "KERNEL_CUSTOM_AXIOMS", n.id, "Le noyau révèle des axiomes non standards.",
                   axioms=n.meta.get("custom_axioms"))
        if "kernel:sorry" in t and not t & HOLE_TAGS:
            g.flag("HIGH", "KERNEL_HIDDEN_SORRY", n.id,
                   "sorryAx détecté par le noyau mais invisible dans le texte (macro, dépendance, `decreasing_by`).")
        if "trust:native_decide" in t and t & {"concludes:RH", "assumes:RH", "equiv:RH"}:
            g.flag("LOW", "TRUSTS_COMPILER", n.id, "native_decide : fait confiance au compilateur (Lean.ofReduceBool).")
    for name, nodes in by_name.items():
        if len({x.source for x in nodes}) < 2 or name.startswith("_anon"):
            continue
        fps = {x.meta["fp"] for x in nodes}
        ml = [x for x in nodes if x.source in MATHLIB_NAMES]
        if len(fps) > 1 and (ml or re.search(r"[Zz]eta|Riemann|LSeries|GRH", name)):
            g.flag("HIGH" if ml else "MEDIUM", "NAME_COLLISION", nodes[0].id,
                   f"`{name}` défini dans {len(nodes)} dépôts avec des énoncés différents"
                   + (" (redéfinit Mathlib)" if ml else "") + ".", repos=sorted({x.source for x in nodes}), key=name)
    adj: dict[str, list[str]] = defaultdict(list)
    for e in g.edges:
        if e.kind == "uses":
            adj[e.src].append(e.dst)
    for comp in tarjan_scc([n.id for n in lean], adj)[:50]:
        g.flag("MEDIUM", "DEPENDENCY_CYCLE", comp[0],
               f"Cycle de {len(comp)} déclarations : ambiguïté de résolution de noms ou bloc mutual.",
               members=comp[:20], key=",".join(sorted(comp))[:200])

    # --- liens articles ↔ dépôts ------------------------------------------
    repo_lc = {r.lower(): r for r, s in g.sources.items() if s["kind"] == "lean_repo"}
    paper_ids = {n.id for n in papers}
    linked_repos: dict[str, set[str]] = defaultdict(set)
    for p in papers:
        for gh in p.meta.get("github", []):
            if gh.lower() in repo_lc:
                linked_repos[p.id].add(repo_lc[gh.lower()])
                g.link(f"repo:{repo_lc[gh.lower()]}", p.id, "formalizes", "URL GitHub dans l'article")
            elif "formal" in p.tags:
                g.flag("LOW", "ARTIFACT_NOT_INGESTED", p.id,
                       f"Article formel pointant vers {gh}, non aspiré (ajouter --repo {gh}).", key=gh)
    for repo, s in g.sources.items():
        for aid in s.get("arxiv_refs", []):
            if f"arxiv:{aid}" in paper_ids:
                linked_repos[f"arxiv:{aid}"].add(repo)
                g.link(f"repo:{repo}", f"arxiv:{aid}", "formalizes", "identifiant arXiv dans README/docstrings")
    for p in papers:
        if "formal" in p.tags and not linked_repos.get(p.id) and not p.meta.get("github"):
            g.flag("LOW", "FORMAL_PAPER_NO_ARTIFACT", p.id, "Article qui annonce une formalisation sans dépôt identifiable.")

    # --- blueprint \lean{} ↔ déclarations -----------------------------------
    full_index: dict[str, list[Node]] = defaultdict(list)
    for n in lean:
        full_index[n.meta["fullname"]].append(n)
    for c in claims:
        for lname in c.meta.get("lean", []):
            cands = full_index.get(lname, [])
            pref = [x for x in cands if x.source in linked_repos.get(c.source, set())] or cands
            if not cands:
                ingested = bool(linked_repos.get(c.source))
                g.flag("MEDIUM" if ingested else "LOW", "GAP_LEAN_DECL_MISSING", c.id,
                       f"\\lean{{{lname}}} introuvable" + (" dans le dépôt lié." if ingested else " (dépôt lié non aspiré)."),
                       key=lname)
                continue
            d = pref[0]
            d.tags.add("blueprint:target")
            g.link(c.id, d.id, "blueprint", f"\\lean{{{lname}}}")
            if "leanok" in c.tags and (d.tags & HOLE_TAGS or "tainted" in d.tags or "kernel:sorry" in d.tags):
                g.flag("HIGH", "LEANOK_BUT_HOLE", c.id,
                       f"Le blueprint marque \\leanok mais `{lname}` contient ou hérite d'un trou.",
                       path=chain(parent, d.id), key=lname)
            c_cond = c.tags & {"assumes:RH", "assumes:GRH"}
            d_cond = d.tags & {"assumes:RH", "assumes:GRH"}
            if d_cond and not c_cond and "conjecture" not in c.tags:
                g.flag("HIGH", "HYP_MISMATCH_EXTRA", c.id,
                       f"Lean `{lname}` suppose {', '.join(sorted(d_cond))} mais l'énoncé papier est inconditionnel.",
                       key=lname)
            elif c_cond and not d_cond and not d.tags & {"concludes:RH", "equiv:RH"}:
                g.flag("MEDIUM", "HYP_MISMATCH_MISSING", c.id,
                       f"L'énoncé papier suppose {', '.join(sorted(c_cond))}, pas `{lname}` : Lean plus fort "
                       "(résultat inconditionnel !) ou hypothèse cachée dans une définition — à inspecter.", key=lname)

    # --- articles : revendications, contradictions, retraits ----------------
    proofs = [p for p in papers if "claims:RH_proof" in p.tags]
    disproofs = [p for p in papers if "claims:RH_disproof" in p.tags]
    for p in proofs + [c for c in claims if "claims:RH_proof" in c.tags]:
        g.flag("HIGH", "EXTRAORDINARY_CLAIM_PAPER", p.id,
               "Revendique une preuve de RH. Statut de référence : ouvert (Mathlib n'a que l'énoncé "
               "`RiemannHypothesis : Prop`, sans preuve). Exiger un artefact vérifié par noyau.",
               published="published" in p.tags)
        for repo in linked_repos.get(p.id, ()):
            for n in lean:
                if n.source == repo and "concludes:RH" in n.tags:
                    g.link(p.id, n.id, "formalizes", "RH revendiqué des deux côtés")
            if any(f.code == "SHADOW_RH" and g.nodes.get(f.node, Node("", "", "", "")).source == repo for f in g.findings):
                g.flag("CRITICAL", "PAPER_PROOF_OF_HOMONYM", p.id,
                       f"L'artefact {repo} redéfinit RiemannHypothesis : la « preuve formelle » vise un homonyme.", key=repo)
    for a in proofs:
        for b in disproofs:
            if a.id == b.id:
                continue
            g.flag("CRITICAL", "CONTRADICTION_RH_VS_NOT_RH", a.id,
                   f"Contradiction frontale : {a.id} revendique RH, {b.id} revendique ¬RH. Au moins un est faux.",
                   other=b.id, key=b.id)
    for n in papers + claims:
        for r in rules:
            if re.search(r["pattern"], f"{n.label} {n.statement}", I):
                g.flag(r["severity"], r["code"], n.id, r["reason"], key=r["code"])
    withdrawn = {p.id for p in papers if "withdrawn" in p.tags}
    for p in papers:
        if p.id in withdrawn:
            g.flag("MEDIUM", "PAPER_WITHDRAWN", p.id, f"Commentaire arXiv : « {p.meta.get('comment')} ».")
    for e in g.edges:
        if e.kind == "cites" and e.dst in withdrawn:
            g.flag("HIGH", "DEPENDS_ON_WITHDRAWN", e.src,
                   f"La preuve cite {e.dst}, marqué retiré/erroné.", key=e.dst)
    for p in papers:
        for aid in p.meta.get("bib_arxiv", []):
            if f"arxiv:{aid}" in withdrawn:
                g.flag("LOW", "BIB_CITES_WITHDRAWN", p.id, f"Bibliographie : cite arxiv:{aid} (retiré).", key=aid)

    # --- matrice de couverture par thème (trous de formalisation) ----------
    matrix: dict[str, dict] = {}
    for topic, (ptxt, plean) in TOPICS.items():
        row = Counter()
        for p in papers:
            if re.search(ptxt, f"{p.label} {p.statement}", I):
                row["papers"] += 1
                row["papers_cond"] += bool(p.tags & {"assumes:RH", "assumes:GRH"})
                row["papers_uncond"] += "unconditional" in p.tags
        for c in claims:
            if re.search(ptxt, c.statement, I) and c.tags & {"assumes:RH", "assumes:GRH"}:
                row["claims_cond"] += 1
                row["claims_cond_formal"] += "blueprint" in c.tags
        for n in lean:
            if re.search(plean, n.label):
                row["lean"] += 1
                row["lean_cond"] += bool(n.tags & {"assumes:RH", "assumes:GRH"})
                row["lean_holes"] += bool(n.tags & HOLE_TAGS or "tainted" in n.tags)
                row["lean_kernel_clean"] += "kernel:clean" in n.tags
        matrix[topic] = dict(row)
        cond = row["papers_cond"] + row["claims_cond"]
        if cond and not row["lean_cond"]:
            g.flag("MEDIUM" if cond >= 3 else "LOW", "GAP_TOPIC_UNFORMALIZED", f"topic:{topic}",
                   f"{cond} résultat(s) conditionnel(s) RH/GRH sur « {topic} », aucune déclaration Lean "
                   f"conditionnelle correspondante ({row['lean']} décl. du thème au total). Cible de formalisation.",
                   key=topic)
        if row["lean"] and row["lean_holes"] / row["lean"] > 0.5 and row["lean"] >= 4:
            g.flag("LOW", "TOPIC_MOSTLY_HOLES", f"topic:{topic}",
                   f"{row['lean_holes']}/{row['lean']} déclarations du thème ont ou héritent d'un trou.", key=topic)
    return matrix


# ---------------------------------------------------------------------------
# Persistance, diff, exports
# ---------------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS runs(run_id TEXT PRIMARY KEY, started TEXT, finished TEXT,
  version TEXT, params TEXT, stats TEXT);
CREATE TABLE IF NOT EXISTS nodes(run_id TEXT, id TEXT, kind TEXT, label TEXT, source TEXT,
  file TEXT, line INT, statement TEXT, tags TEXT, meta TEXT, PRIMARY KEY(run_id, id));
CREATE TABLE IF NOT EXISTS edges(run_id TEXT, src TEXT, dst TEXT, kind TEXT, evidence TEXT);
CREATE TABLE IF NOT EXISTS findings(run_id TEXT, fp TEXT, severity TEXT, code TEXT, node TEXT,
  message TEXT, evidence TEXT);
CREATE TABLE IF NOT EXISTS sources(run_id TEXT, id TEXT, meta TEXT);
CREATE INDEX IF NOT EXISTS f_run ON findings(run_id);
"""


def persist(db: Path, run_id: str, started: str, params: dict, g: Graph, stats: dict) -> dict:
    con = sqlite3.connect(db)
    con.executescript(SCHEMA)
    prev = con.execute("SELECT run_id FROM runs ORDER BY finished DESC LIMIT 1").fetchone()
    with con:
        con.execute("INSERT INTO runs VALUES(?,?,?,?,?,?)", (run_id, started, utc_now(), __version__,
                    json.dumps(params), json.dumps(stats)))
        con.executemany("INSERT INTO nodes VALUES(?,?,?,?,?,?,?,?,?,?)", [
            (run_id, n.id, n.kind, n.label, n.source, n.file, n.line, n.statement,
             json.dumps(sorted(n.tags)), json.dumps(n.meta, default=str)) for n in g.nodes.values()])
        con.executemany("INSERT INTO edges VALUES(?,?,?,?,?)",
                        [(run_id, e.src, e.dst, e.kind, e.evidence) for e in g.edges])
        con.executemany("INSERT INTO findings VALUES(?,?,?,?,?,?,?)", [
            (run_id, f.fp, f.severity, f.code, f.node, f.message, json.dumps(f.evidence, default=str))
            for f in g.findings])
        con.executemany("INSERT INTO sources VALUES(?,?,?)",
                        [(run_id, k, json.dumps(v, default=str)) for k, v in g.sources.items()])
    diff = {"previous_run": prev[0] if prev else None, "new": [], "resolved": []}
    if prev:
        old = {r[0]: r for r in con.execute("SELECT fp, severity, code, node, message FROM findings WHERE run_id=?", prev)}
        cur = {f.fp: f for f in g.findings}
        diff["new"] = [cur[k] for k in cur.keys() - old.keys()]
        diff["resolved"] = [old[k] for k in old.keys() - cur.keys()]
    con.close()
    return diff


def write_graph(out: Path, g: Graph) -> None:
    data = {"version": __version__, "generated": utc_now(),
            "nodes": [{"id": n.id, "kind": n.kind, "label": n.label, "source": n.source, "file": n.file,
                       "line": n.line, "tags": sorted(n.tags), "statement": n.statement,
                       "meta": n.meta} for n in g.nodes.values()],
            "edges": [e.__dict__ for e in g.edges], "sources": g.sources}
    (out / "graph.json").write_text(json.dumps(data, indent=1, default=str, ensure_ascii=False))
    esc = lambda s: (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;"))
    lines = ['<?xml version="1.0" encoding="UTF-8"?>',
             '<graphml xmlns="http://graphml.graphdrawing.org/xmlns">',
             '<key id="k" for="node" attr.name="kind" attr.type="string"/>',
             '<key id="l" for="node" attr.name="label" attr.type="string"/>',
             '<key id="t" for="node" attr.name="tags" attr.type="string"/>',
             '<key id="s" for="node" attr.name="source" attr.type="string"/>',
             '<key id="e" for="edge" attr.name="kind" attr.type="string"/>',
             '<graph edgedefault="directed">']
    present = set(g.nodes)
    for n in g.nodes.values():
        lines.append(f'<node id="{esc(n.id)}"><data key="k">{n.kind}</data><data key="l">{esc(n.label)}</data>'
                     f'<data key="t">{esc(" ".join(sorted(n.tags)))}</data><data key="s">{esc(n.source)}</data></node>')
    for i, e in enumerate(g.edges):
        if e.src in present and e.dst in present:
            lines.append(f'<edge id="e{i}" source="{esc(e.src)}" target="{esc(e.dst)}"><data key="e">{e.kind}</data></edge>')
    (out / "graph.graphml").write_text("\n".join(lines + ["</graph></graphml>"]))


def write_report(out: Path, g: Graph, matrix: dict, diff: dict, stats: dict) -> None:
    F = sorted(g.findings, key=lambda f: (-SEV[f.severity], f.code, f.node))
    L = [f"# RH Omega Ingest — rapport de validation croisée", "",
         f"Généré {utc_now()} · v{__version__} · " + " · ".join(f"{k} {v}" for k, v in stats.items()), "",
         "> Signaux automatiques, pas des verdicts. Seul `kernel:*` provient du noyau Lean ; "
         "le reste est heuristique (texte). Aucun statut n'est promu.", "",
         "## Synthèse", "", "| Gravité | Nombre |", "|---|---|"]
    cnt = Counter(f.severity for f in F)
    L += [f"| {s} | {cnt.get(s, 0)} |" for s in SEV]
    L += ["", "| Code | Nombre |", "|---|---|"] + \
         [f"| `{c}` | {k} |" for c, k in Counter(f.code for f in F).most_common()]
    if diff.get("previous_run"):
        L += ["", f"## Depuis le run précédent ({diff['previous_run'][:8]})", "",
              f"**{len(diff['new'])} nouveaux signaux**, {len(diff['resolved'])} résolus.", ""]
        L += [f"- 🆕 **{f.severity}** `{f.code}` — {f.node} : {f.message}" for f in
              sorted(diff["new"], key=lambda f: -SEV[f.severity])[:60]]
        L += [f"- ✅ `{r[2]}` — {r[3]}" for r in diff["resolved"][:30]]
    L += ["", "## Signaux", ""]
    for sev in SEV:
        block = [f for f in F if f.severity == sev]
        if not block:
            continue
        L += [f"### {sev} ({len(block)})", ""]
        for f in block[:150]:
            n = g.nodes.get(f.node)
            where = f" — `{n.file}:{n.line}`" if n and n.file else ""
            L.append(f"- `{f.code}` **{f.node}**{where}  \n  {f.message}")
            for k in ("path", "statement", "binders", "axioms", "other", "members"):
                if f.evidence.get(k):
                    v = f.evidence[k]
                    L.append(f"  - {k} : `{' → '.join(v) if k == 'path' else squash(str(v), 300)}`")
        if len(block) > 150:
            L.append(f"- … {len(block) - 150} de plus dans findings.json")
        L.append("")
    L += ["## Couverture par thème (frontière de formalisation)", "",
          "| Thème | Articles | dont cond. RH/GRH | Énoncés cond. | dont \\lean | Décl. Lean | cond. | trous | noyau OK |",
          "|---|---|---|---|---|---|---|---|---|"]
    for t, r in sorted(matrix.items(), key=lambda kv: -(kv[1].get("papers_cond", 0) + kv[1].get("claims_cond", 0))):
        L.append(f"| {t} | {r.get('papers', 0)} | {r.get('papers_cond', 0)} | {r.get('claims_cond', 0)} | "
                 f"{r.get('claims_cond_formal', 0)} | {r.get('lean', 0)} | {r.get('lean_cond', 0)} | "
                 f"{r.get('lean_holes', 0)} | {r.get('lean_kernel_clean', 0)} |")
    L += ["", "## Sources Lean", "", "| Dépôt | Commit | Toolchain | Fichiers | Décl. | Trous | Contaminées | Noyau |",
          "|---|---|---|---|---|---|---|---|"]
    for repo, s in sorted(g.sources.items()):
        if s["kind"] != "lean_repo":
            continue
        ns = [n for n in g.of_kind("lean_decl") if n.source == repo]
        L.append(f"| {repo} | `{s['commit'][:10]}` | {s['toolchain'] or '—'} | {s['lean_files']} | {s['decls']} | "
                 f"{sum(bool(n.tags & HOLE_TAGS) for n in ns)} | {sum('tainted' in n.tags for n in ns)} | "
                 f"{s.get('kernel_checked', '—')} |")
    rh = [n for n in g.of_kind("lean_decl") if n.tags & {"concludes:RH", "concludes:notRH", "equiv:RH", "assumes:RH", "assumes:GRH", "equiv:GRH"}]
    L += ["", f"## Déclarations Lean touchant RH/GRH ({len(rh)})", "", "| Déclaration | Dépôt | Rôle | État |", "|---|---|---|---|"]
    for n in sorted(rh, key=lambda n: (n.source, n.label))[:300]:
        role = ", ".join(t for t in sorted(n.tags) if t.split(":")[0] in ("concludes", "equiv", "assumes"))
        state = ", ".join(t for t in sorted(n.tags) if t.startswith(("hole", "kernel", "trust")) or t == "tainted") or "aucun trou visible"
        L.append(f"| `{n.label}` | {n.source} | {role} | {state} |")
    pp = g.of_kind("paper")
    L += ["", f"## Articles ({len(pp)})", "", "| arXiv | Titre | Étiquettes | Énoncés |", "|---|---|---|---|"]
    for p in sorted(pp, key=lambda p: p.meta.get("published") or "", reverse=True)[:300]:
        L.append(f"| [{p.id[6:]}](https://arxiv.org/abs/{p.id[6:]}) | {squash(p.label, 90).replace('|', '/')} | "
                 f"{' '.join(sorted(p.tags))} | {p.meta.get('claims', '—')} |")
    (out / "report.md").write_text("\n".join(L) + "\n")
    (out / "findings.json").write_text(json.dumps(
        [{"fp": f.fp, **f.__dict__} for f in F], indent=1, default=str, ensure_ascii=False))


def write_omega_script(out: Path, g: Graph, omega: str) -> int:
    """Brouillons pour le registre RH Omega v4 : AUCUNE promotion, statut draft."""
    lines = ["#!/usr/bin/env bash", "# Généré par rh_ingest — entrées 'draft' uniquement ; revue humaine requise.",
             "set -euo pipefail", f'OMEGA="${{OMEGA:-python3 {omega}}}"', ""]
    k = 0
    for n in g.nodes.values():
        cond = n.tags & {"assumes:RH", "assumes:GRH", "equiv:RH", "equiv:GRH"}
        if not cond or "tainted" in n.tags or n.tags & HOLE_TAGS or "withdrawn" in n.tags \
                or "withdrawn" in g.nodes.get(n.source, n).tags:
            continue
        if n.kind not in ("lean_decl", "claim", "paper"):
            continue
        ref = (f"arXiv:{n.source[6:]}" if n.source.startswith("arxiv:")
               else f"lean:{n.source}@{n.meta.get('commit', '')[:12]}:{n.meta.get('fullname', '')}")
        tags = ["auto:ingest", f"kind:{n.kind}", *sorted(cond)] + (["kernel:clean"] if "kernel:clean" in n.tags else [])
        cmd = ["$OMEGA", "add-theorem", "--name", squash(n.label, 120), "--statement", squash(n.statement, 500),
               "--ref", ref] + [x for t in tags for x in ("--tag", t)]
        lines.append(" ".join(c if c == "$OMEGA" else shlex.quote(c) for c in cmd))
        k += 1
    (out / "omega_import.sh").write_text("\n".join(lines) + "\n")
    return k


# ---------------------------------------------------------------------------
# Orchestration
# ---------------------------------------------------------------------------

def cmd_run(a: argparse.Namespace) -> int:
    started, run_id = utc_now(), uuid.uuid4().hex
    work = Path(a.workdir).resolve()
    out = work / "out"
    out.mkdir(parents=True, exist_ok=True)
    http = Http(work / "cache", a.offline)
    g = Graph()
    rules = list(CONTRADICTION_RULES)
    if a.rules:
        rules += json.loads(Path(a.rules).read_text())

    # 1-2. dépôts
    specs = list(dict.fromkeys(([] if a.no_seeds else SEED_REPOS) + a.repo +
                               ([] if a.no_github or a.offline else discover_github(http, a.max_repos))))
    acquired: list[tuple[str, Path]] = []
    for spec in specs:
        log(f"dépôt : {spec}")
        r = acquire_repo(spec, work, a.offline)
        if r:
            ingest_repo(r[0], r[1], g)
            acquired.append(r)
    resolve_lean_edges(g)
    for repo, s in g.sources.items():
        if s.get("kind") == "lean_repo":
            g.add(Node(id=f"repo:{repo}", kind="repo", label=repo, source=repo, meta=dict(s)))
    if a.kernel:
        for repo, root in acquired:
            if repo not in MATHLIB_NAMES:
                kernel_probe(g, repo, root, a.kernel_timeout)

    # 3. articles
    papers: list[dict] = []
    for f in a.arxiv_atom:
        papers += parse_atom(Path(f).read_bytes())
    if not a.no_arxiv and not a.offline:
        papers += discover_arxiv(http, a.max_papers)
    for aid in a.arxiv_id:
        data = http.get("https://export.arxiv.org/api/query?id_list=" + aid, ttl=86400)
        papers += parse_atom(data) if data else []
    seen: set[str] = set()
    local_src = dict(s.split("=", 1) for s in a.paper_source)
    for p in papers:
        if p["id"] in seen:
            continue
        seen.add(p["id"])
        node = ingest_paper(p, g)
        files: dict[str, str] = {}
        if p["id"] in local_src:
            src = Path(local_src[p["id"]])
            files = ({q.name: q.read_text(errors="replace") for q in src.rglob("*") if q.suffix in (".tex", ".bbl", ".bib")}
                     if src.is_dir() else {src.name: src.read_text(errors="replace")})
        elif a.arxiv_source and not a.offline and (
                node.tags & {"assumes:RH", "assumes:GRH", "equiv:RH", "formal", "claims:RH_proof", "claims:RH_disproof"}):
            files = fetch_arxiv_source(http, p["id"])
        if files:
            ingest_tex(node, files, g)

    # 4-5. validation
    matrix = validate(g, rules)
    stats = {"dépôts": sum(s["kind"] == "lean_repo" for s in g.sources.values()),
             "décl. Lean": len(g.of_kind("lean_decl")), "articles": len(g.of_kind("paper")),
             "énoncés": len(g.of_kind("claim")), "arêtes": len(g.edges), "signaux": len(g.findings)}
    diff = persist(work / "rh_ingest.db", run_id, started, vars(a), g, stats)
    write_graph(out, g)
    write_report(out, g, matrix, diff, stats)
    k = write_omega_script(out, g, a.omega)
    log(f"terminé : {stats} · {k} brouillons Omega · sorties dans {out}")
    worst = max((SEV[f.severity] for f in g.findings), default=-1)
    return 2 if a.fail_on and worst >= SEV[a.fail_on] else 0


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="Pipeline complet : découverte → graphe → validation → rapport.")
    r.add_argument("--workdir", default="rh_workspace")
    r.add_argument("--repo", action="append", default=[], help="owner/name, URL GitHub ou dossier local")
    r.add_argument("--no-seeds", action="store_true", help="ne pas aspirer Mathlib/PNT+")
    r.add_argument("--no-github", action="store_true")
    r.add_argument("--no-arxiv", action="store_true")
    r.add_argument("--max-repos", type=int, default=40)
    r.add_argument("--max-papers", type=int, default=300)
    r.add_argument("--arxiv-id", action="append", default=[])
    r.add_argument("--arxiv-atom", action="append", default=[], help="fichier Atom local (tests, hors-ligne)")
    r.add_argument("--arxiv-source", action="store_true", help="télécharger les sources LaTeX pertinentes")
    r.add_argument("--paper-source", action="append", default=[], metavar="ID=PATH")
    r.add_argument("--kernel", action="store_true", help="lake build + #print axioms (lent, fiable)")
    r.add_argument("--kernel-timeout", type=int, default=3600)
    r.add_argument("--offline", action="store_true", help="cache et copies locales uniquement")
    r.add_argument("--rules", help="règles de contradiction supplémentaires (JSON)")
    r.add_argument("--omega", default="rh_omega.py", help="chemin du registre v4 pour omega_import.sh")
    r.add_argument("--fail-on", choices=list(SEV), help="code retour 2 si un signal atteint ce niveau (CI)")
    a = ap.parse_args(argv)
    try:
        return cmd_run(a)
    except KeyboardInterrupt:
        return 130
    except (OSError, sqlite3.Error, json.JSONDecodeError) as exc:
        log(f"erreur : {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
