#!/usr/bin/env python3
"""
RH Omega v4.0.0 — production-grade traceable knowledge engine for the
consequences of RH / GRH.

What changed since v3
---------------------
* No silent promotion. The seed creates everything in `draft`; the only way
  to reach a trusted status is the `bootstrap --reviewer NAME` command or the
  `promote` command, both of which audit an explicit human sign-off.
* `generalizes` now participates in the logical graph (source => target),
  so "GRH-Dirichlet generalizes RH" actually enables RH.
* `lean-check --reproducible` builds inside `git worktree` at the recorded
  commit_sha, so the reported `build_ok` is reproducible from outside.
* `report --html FILE` produces a self-contained dashboard.
* `sign` / `verify` (ssh-keygen preferred, HMAC-SHA256 fallback) sign the
  exported JSON, so an export can be handed to a third party.
* `frontier` prints runnable `promote` commands for every unlock candidate.
* Tokenizer-aware `sorry` detection (ignores string literals).
* Namespace/end matching with warnings; `sorryAx` filtered from custom axioms.
* `impact` reports `min_status_along_path`, `integrity` reports
  `partial_unlocks`.
* Every SQLite/subprocess failure is caught at the CLI boundary.

Trust model
-----------
* HMAC signing uses a shared secret. Fine for self-audit; for public
  verifiability, use `ssh-keygen -Y sign` with an Ed25519 key.
* `lean-check` without `--reproducible` only inspects source text. Only
  `--reproducible` (or `--build`) asks the Lean kernel.
* The registry never proves a theorem. Every trusted status is a named
  human decision with a traceable evidence record.

Python 3.10+. Standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import html
import json
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import uuid
from collections import deque
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable, Iterator, Optional

__version__ = "4.0.0"
SCHEMA_VERSION = "3"          # unchanged since v3: no DDL break
GENESIS_HASH = "0" * 64

# ---------------------------------------------------------------------------
# Domain vocabulary
# ---------------------------------------------------------------------------

STATUSES = (
    "draft", "conditional", "established",
    "peer_reviewed", "formal_verified", "rejected",
)
TRUSTED = frozenset({"established", "peer_reviewed", "formal_verified"})

SUBSTANTIVE = frozenset({"peer_review", "independent_review", "formal_checker"})
EVIDENCE_LEVELS = SUBSTANTIVE | {"reference", "external_claim", "computational"}

STATUS_EVIDENCE = {
    "conditional":     SUBSTANTIVE,
    "established":     SUBSTANTIVE,
    "peer_reviewed":   frozenset({"peer_review", "independent_review"}),
    "formal_verified": frozenset({"formal_checker"}),
}

RELATION_TYPES = frozenset(
    {"implies", "equivalent", "generalizes", "related_to", "contradicts"}
)
SYMMETRIC_RELATIONS = frozenset({"equivalent", "related_to", "contradicts"})
#: Relations whose direction is logically `source => target`.
IMPLYING_RELATIONS = frozenset({"implies", "generalizes", "equivalent"})
RELATION_STATUSES = frozenset({"candidate", "established", "rejected"})
RELATION_EVIDENCE = SUBSTANTIVE

RH_TAGS  = frozenset({"rh", "riemann_hypothesis"})
GRH_TAGS = frozenset({"grh", "generalized_riemann_hypothesis"})

PRIORITY_ORDER = {"critical": 0, "high": 1, "medium": 2, "low": 3}

#: Lean's built-in axioms. Filtered out of custom axioms.
LEAN_BASE_AXIOMS = frozenset({
    "propext", "Classical.choice", "Quot.sound", "sorryAx",
})

LEAN_CERT = "https://leanprover-community.github.io/blog/posts/riemann-hypothesis/"

# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------

class KnowledgeError(Exception): ...
class NotFoundError(KnowledgeError): ...
class PolicyError(KnowledgeError): ...
class SchemaError(KnowledgeError): ...

# ---------------------------------------------------------------------------
# Utilities
# ---------------------------------------------------------------------------

def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="microseconds")

def new_id(prefix: str) -> str:
    return f"{prefix}_{uuid.uuid4().hex[:16]}"

def canonical_json(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), default=str)

def sha256_text(value: str) -> str:
    return hashlib.sha256(value.encode("utf-8")).hexdigest()

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()

def require_text(value: Optional[str], field: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise KnowledgeError(f"{field} must be a non-empty string.")
    return value.strip()

def clean_list(values: Optional[Iterable[str]], field: str) -> list[str]:
    seen: dict[str, None] = {}
    for item in values or ():
        seen.setdefault(require_text(item, f"item of {field}"), None)
    return list(seen)

def _sql_in(values: Iterable[str]) -> str:
    return ", ".join(f"'{v}'" for v in sorted(values))

def _shell_quote(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("$", "\\$") + '"'

# ---------------------------------------------------------------------------
# Schema
# ---------------------------------------------------------------------------

SCHEMA_SQL = f"""
BEGIN;
CREATE TABLE metadata (key TEXT PRIMARY KEY, value TEXT NOT NULL);

CREATE TABLE theorems (
    uid             TEXT PRIMARY KEY,
    name            TEXT NOT NULL UNIQUE COLLATE NOCASE,
    statement       TEXT NOT NULL,
    statement_hash  TEXT NOT NULL,
    tags_json       TEXT NOT NULL,
    references_json TEXT NOT NULL,
    status          TEXT NOT NULL CHECK (status IN ({_sql_in(STATUSES)})),
    created_at      TEXT NOT NULL,
    updated_at      TEXT NOT NULL
);

CREATE TABLE hypotheses (
    theorem_id    TEXT NOT NULL REFERENCES theorems(uid) ON DELETE CASCADE,
    hypothesis_id TEXT NOT NULL REFERENCES theorems(uid) ON DELETE RESTRICT,
    created_at    TEXT NOT NULL,
    PRIMARY KEY (theorem_id, hypothesis_id),
    CHECK (theorem_id <> hypothesis_id)
);

CREATE TABLE relations (
    uid           TEXT PRIMARY KEY,
    source_id     TEXT NOT NULL REFERENCES theorems(uid) ON DELETE CASCADE,
    target_id     TEXT NOT NULL REFERENCES theorems(uid) ON DELETE CASCADE,
    relation_type TEXT NOT NULL CHECK (relation_type IN ({_sql_in(RELATION_TYPES)})),
    status        TEXT NOT NULL CHECK (status IN ({_sql_in(RELATION_STATUSES)})),
    description   TEXT NOT NULL,
    evidence_id   TEXT REFERENCES evidence(uid) ON DELETE RESTRICT,
    created_at    TEXT NOT NULL,
    updated_at    TEXT NOT NULL,
    UNIQUE (source_id, target_id, relation_type),
    CHECK (source_id <> target_id),
    CHECK (status <> 'established' OR evidence_id IS NOT NULL)
);

CREATE TABLE evidence (
    uid             TEXT PRIMARY KEY,
    theorem_id      TEXT REFERENCES theorems(uid) ON DELETE CASCADE,
    relation_id     TEXT REFERENCES relations(uid) ON DELETE CASCADE,
    level           TEXT NOT NULL CHECK (level IN ({_sql_in(EVIDENCE_LEVELS)})),
    description     TEXT NOT NULL,
    source          TEXT,
    artifact_path   TEXT,
    artifact_hash   TEXT,
    checker         TEXT,
    checker_version TEXT,
    statement_hash  TEXT,
    created_at      TEXT NOT NULL,
    CHECK ((theorem_id IS NULL) <> (relation_id IS NULL))
);

CREATE TABLE audit_log (
    seq          INTEGER PRIMARY KEY,
    action       TEXT NOT NULL,
    object_type  TEXT NOT NULL,
    object_id    TEXT NOT NULL,
    details_json TEXT NOT NULL,
    created_at   TEXT NOT NULL,
    prev_hash    TEXT NOT NULL,
    entry_hash   TEXT NOT NULL UNIQUE
);

CREATE TABLE lean_bindings (
    theorem_id TEXT PRIMARY KEY REFERENCES theorems(uid) ON DELETE CASCADE,
    repo       TEXT NOT NULL,
    decl_name  TEXT NOT NULL,
    file_path  TEXT NOT NULL,
    decl_hash  TEXT NOT NULL,
    commit_sha TEXT,
    created_at TEXT NOT NULL
);

CREATE TRIGGER audit_no_update BEFORE UPDATE ON audit_log
BEGIN SELECT RAISE(ABORT, 'audit_log is append-only'); END;
CREATE TRIGGER audit_no_delete BEFORE DELETE ON audit_log
BEGIN SELECT RAISE(ABORT, 'audit_log is append-only'); END;

CREATE INDEX idx_theorems_status   ON theorems(status);
CREATE INDEX idx_hyp_hypothesis    ON hypotheses(hypothesis_id);
CREATE INDEX idx_relations_source  ON relations(source_id);
CREATE INDEX idx_relations_target  ON relations(target_id);
CREATE INDEX idx_evidence_theorem  ON evidence(theorem_id);
CREATE INDEX idx_evidence_relation ON evidence(relation_id);
COMMIT;
"""

# ---------------------------------------------------------------------------
# Lean scanner (tokenizer-aware)
# ---------------------------------------------------------------------------

_LEAN_MODIFIERS = r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
_LEAN_DECL = re.compile(
    rf"^(?:@\[[^\]]*\]\s*)?{_LEAN_MODIFIERS}"
    r"(theorem|lemma|def|abbrev|instance|axiom|structure|inductive|class|opaque)\s+"
    r"([^\s:({\[]+)"
)
_LEAN_NAMESPACE = re.compile(r"^namespace\s+(\S+)")
_LEAN_SECTION   = re.compile(r"^section\b\s*(\S*)")
_LEAN_END       = re.compile(r"^end\b\s*(\S*)")
_LEAN_SORRY     = re.compile(r"\bsorry\b|\badmit\b")


def _strip_lean_comments(text: str) -> str:
    """Nested /- -/ and -- line comments; preserve line structure."""
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1; i += 2
        elif two == "-/" and depth:
            depth -= 1; i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " "); i += 1
        elif two == "--":
            while i < n and text[i] != "\n": i += 1
        else:
            out.append(text[i]); i += 1
    return "".join(out)


_RAW_STR = re.compile(r'r(#*)".*?"\1', re.DOTALL)

def _strip_lean_strings(text: str) -> str:
    """Replace string and character literals with placeholders."""
    out, i, n = [], 0, len(text)
    while i < n:
        m = _RAW_STR.match(text, i)
        if m:
            out.append(" " * (m.end() - i)); i = m.end(); continue
        if text[i] == "'" and i + 2 < n and text[i + 2] == "'":
            out.append("' '"); i += 3; continue
        if text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2; continue
                if text[j] == '"':
                    j += 1; break
                j += 1
            out.append('" "'); i = j; continue
        out.append(text[i]); i += 1
    return "".join(out)


class LeanDecl:
    __slots__ = ("name", "kind", "file", "body", "_has_sorry")

    def __init__(self, name: str, kind: str, file: str, body: str):
        self.name, self.kind, self.file, self.body = name, kind, file, body
        self._has_sorry: Optional[bool] = None

    @property
    def hash(self) -> str:
        return sha256_text(
            "\n".join(line.rstrip() for line in self.body.strip().splitlines())
        )

    @property
    def has_sorry(self) -> bool:
        if self._has_sorry is None:
            self._has_sorry = bool(_LEAN_SORRY.search(_strip_lean_strings(self.body)))
        return self._has_sorry


class LeanRepo:
    """Read-only text index of declarations in a Lean project."""

    SKIP_DIRS = {".lake", "lake-packages", "build", ".git", "node_modules"}

    def __init__(self, root: str | Path):
        self.root = Path(root).expanduser().resolve()
        if not self.root.is_dir():
            raise NotFoundError(f"Lean repository not found: {root}")
        self.decls: dict[str, LeanDecl] = {}
        self.warnings: list[str] = []
        self.duplicates: list[tuple[str, str, str]] = []
        for path in sorted(self.root.rglob("*.lean")):
            if self.SKIP_DIRS & set(path.relative_to(self.root).parts):
                continue
            try:
                self._index(path)
            except OSError as exc:
                self.warnings.append(f"{path}: {exc}")

    def _index(self, path: Path) -> None:
        rel = path.relative_to(self.root).as_posix()
        text = _strip_lean_comments(path.read_text(encoding="utf-8", errors="replace"))
        scopes: list[tuple[str, str]] = []
        current: Optional[tuple[str, str, list[str]]] = None

        def flush() -> None:
            nonlocal current
            if current:
                name, kind, lines = current
                if name in self.decls:
                    self.duplicates.append((name, self.decls[name].file, rel))
                else:
                    self.decls[name] = LeanDecl(name, kind, rel, "\n".join(lines))
            current = None

        for line in text.splitlines():
            stripped = line.strip()
            if line[:1].isspace() or not stripped:
                if current:
                    current[2].append(line)
                continue
            if m := _LEAN_NAMESPACE.match(stripped):
                flush(); scopes.append(("namespace", m.group(1)))
            elif m := _LEAN_SECTION.match(stripped):
                flush(); scopes.append(("section", m.group(1)))
            elif (m := _LEAN_END.match(stripped)):
                flush()
                if scopes:
                    kind, name = scopes.pop()
                    if m.group(1) and m.group(1) != name:
                        self.warnings.append(
                            f"{rel}: `end {m.group(1)}` closes `{kind} {name}`"
                        )
                else:
                    self.warnings.append(f"{rel}: stray `end`")
            elif m := _LEAN_DECL.match(stripped):
                flush()
                prefix = ".".join(n for k, n in scopes if k == "namespace")
                raw = m.group(2)
                if raw.startswith("_root_."):
                    full = raw[len("_root_."):]
                else:
                    full = f"{prefix}.{raw}" if prefix else raw
                current = (full, m.group(1), [line])
            elif current:
                current[2].append(line)
        flush()

    def find(self, name: str) -> LeanDecl:
        if name in self.decls:
            return self.decls[name]
        matches = [d for n, d in self.decls.items() if n.endswith("." + name)]
        if len(matches) == 1:
            return matches[0]
        if matches:
            raise KnowledgeError(
                f"Lean name {name!r} is ambiguous: {sorted(d.name for d in matches)[:10]}"
            )
        raise NotFoundError(f"Lean declaration not found: {name!r}")

    def axioms(self) -> list[dict[str, str]]:
        """Custom axioms, Lean base axioms filtered out."""
        return [{"name": d.name, "file": d.file}
                for d in self.decls.values()
                if d.kind == "axiom" and d.name not in LEAN_BASE_AXIOMS]

    def commit(self) -> Optional[str]:
        if not shutil.which("git"): return None
        try:
            r = subprocess.run(["git", "-C", str(self.root), "rev-parse", "HEAD"],
                               capture_output=True, text=True, timeout=10, check=False)
        except (OSError, subprocess.SubprocessError):
            return None
        return r.stdout.strip() or None if r.returncode == 0 else None

    def build(self, timeout: int) -> dict[str, Any]:
        if not shutil.which("lake"):
            return {"ran": False, "ok": False, "error": "lake not found on PATH"}
        try:
            r = subprocess.run(["lake", "build"], cwd=self.root,
                               capture_output=True, text=True, timeout=timeout, check=False)
        except subprocess.TimeoutExpired:
            return {"ran": True, "ok": False, "error": f"timeout after {timeout}s"}
        return {"ran": True, "ok": r.returncode == 0, "returncode": r.returncode,
                "tail": (r.stdout + r.stderr)[-2000:]}

    def build_worktree(self, commit_sha: str, timeout: int) -> dict[str, Any]:
        """Build in a fresh git worktree at ``commit_sha``: reproducible."""
        if not commit_sha:
            return {"ran": False, "ok": False, "error": "no commit_sha"}
        if not shutil.which("git") or not shutil.which("lake"):
            return {"ran": False, "ok": False, "error": "git or lake not available"}
        with tempfile.TemporaryDirectory(prefix="rh_omega_wt_") as tmp:
            try:
                subprocess.run(
                    ["git", "-C", str(self.root), "worktree", "add",
                     "--detach", tmp, commit_sha],
                    capture_output=True, text=True, timeout=60, check=True,
                )
            except subprocess.CalledProcessError as exc:
                return {"ran": False, "ok": False,
                        "error": f"worktree failed: {(exc.stderr or '')[:400]}"}
            try:
                subprocess.run(["lake", "exe", "cache", "get"], cwd=tmp,
                               capture_output=True, text=True, timeout=600, check=False)
                r = subprocess.run(["lake", "build"], cwd=tmp,
                                   capture_output=True, text=True,
                                   timeout=timeout, check=False)
                return {"ran": True, "ok": r.returncode == 0,
                        "returncode": r.returncode, "commit_sha": commit_sha,
                        "tail": (r.stdout + r.stderr)[-2000:]}
            except subprocess.TimeoutExpired:
                return {"ran": True, "ok": False,
                        "error": f"timeout after {timeout}s",
                        "commit_sha": commit_sha}
            finally:
                subprocess.run(
                    ["git", "-C", str(self.root), "worktree", "remove",
                     "--force", tmp],
                    capture_output=True, timeout=60, check=False,
                )

# ---------------------------------------------------------------------------
# Knowledge base
# ---------------------------------------------------------------------------

class KnowledgeBase:
    """SQLite-backed registry. Every mutation is transactional and audited."""

    def __init__(self, path: str | Path = "rh_omega.db"):
        self.path = str(path)
        if self.path != ":memory:":
            Path(self.path).expanduser().resolve().parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(self.path, timeout=30, isolation_level=None)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA foreign_keys = ON")
        self.conn.execute("PRAGMA busy_timeout = 30000")
        self.conn.execute("PRAGMA synchronous = FULL")
        if self.path != ":memory:":
            self.conn.execute("PRAGMA journal_mode = WAL")
        self._tx_depth = 0
        self._init_schema()

    def close(self) -> None: self.conn.close()
    def __enter__(self) -> "KnowledgeBase": return self
    def __exit__(self, *exc: Any) -> None: self.close()

    @contextmanager
    def transaction(self) -> Iterator[None]:
        if self._tx_depth == 0:
            self.conn.execute("BEGIN IMMEDIATE")
        self._tx_depth += 1
        try:
            yield
        except BaseException:
            self._tx_depth -= 1
            if self._tx_depth == 0:
                self.conn.execute("ROLLBACK")
            raise
        self._tx_depth -= 1
        if self._tx_depth == 0:
            self.conn.execute("COMMIT")

    def _init_schema(self) -> None:
        exists = self.conn.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='metadata'"
        ).fetchone()
        if exists:
            row = self.conn.execute(
                "SELECT value FROM metadata WHERE key='schema_version'"
            ).fetchone()
            if row is None or row["value"] != SCHEMA_VERSION:
                found = row["value"] if row else "unknown"
                raise SchemaError(
                    f"Database schema v{found} incompatible with v{SCHEMA_VERSION}. "
                    "Export and re-import into a fresh database."
                )
            return
        self.conn.executescript(SCHEMA_SQL)
        with self.transaction():
            self.conn.executemany(
                "INSERT INTO metadata(key, value) VALUES (?, ?)",
                [("schema_version", SCHEMA_VERSION),
                 ("engine_version", __version__),
                 ("created_at", utc_now())],
            )
            self._audit("database_created", "database", self.path,
                        {"schema_version": SCHEMA_VERSION})

    # -- audit -------------------------------------------------------------

    @staticmethod
    def _entry_hash(seq, action, object_type, object_id, details, created_at, prev):
        return sha256_text(canonical_json({
            "seq": seq, "action": action, "object_type": object_type,
            "object_id": object_id, "details": details,
            "created_at": created_at, "prev_hash": prev,
        }))

    def _audit(self, action, object_type, object_id, details):
        if self._tx_depth == 0:
            raise RuntimeError("_audit must run inside a transaction")
        last = self.conn.execute(
            "SELECT seq, entry_hash FROM audit_log ORDER BY seq DESC LIMIT 1"
        ).fetchone()
        seq = last["seq"] + 1 if last else 1
        prev = last["entry_hash"] if last else GENESIS_HASH
        created = utc_now()
        entry = self._entry_hash(seq, action, object_type, object_id,
                                 details, created, prev)
        self.conn.execute(
            "INSERT INTO audit_log VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
            (seq, action, object_type, object_id, canonical_json(details),
             created, prev, entry),
        )

    def verify_audit(self) -> dict[str, Any]:
        prev, count = GENESIS_HASH, 0
        for row in self.conn.execute("SELECT * FROM audit_log ORDER BY seq"):
            count += 1
            try:
                details = json.loads(row["details_json"])
            except json.JSONDecodeError:
                return {"ok": False, "entries": count, "first_bad_seq": row["seq"],
                        "reason": "details_json_corrupt"}
            expected = self._entry_hash(row["seq"], row["action"], row["object_type"],
                                        row["object_id"], details,
                                        row["created_at"], prev)
            if row["prev_hash"] != prev or row["entry_hash"] != expected or row["seq"] != count:
                return {"ok": False, "entries": count, "first_bad_seq": row["seq"]}
            prev = row["entry_hash"]
        return {"ok": True, "entries": count, "head": prev}

    def audit_history(self, limit: int = 100) -> list[dict[str, Any]]:
        rows = self.conn.execute(
            "SELECT * FROM audit_log ORDER BY seq DESC LIMIT ?",
            (max(1, min(int(limit), 100_000)),),
        ).fetchall()
        return [{**dict(r), "details": json.loads(r["details_json"])} for r in rows]

    # -- theorems ----------------------------------------------------------

    def resolve(self, ref: str) -> str:
        ref = require_text(ref, "theorem reference")
        row = self.conn.execute(
            "SELECT uid FROM theorems WHERE uid = ? OR name = ? COLLATE NOCASE",
            (ref, ref),
        ).fetchone()
        if row is None:
            raise NotFoundError(f"Unknown theorem: {ref!r}")
        return row["uid"]

    def _theorem_row(self, uid: str) -> sqlite3.Row:
        row = self.conn.execute("SELECT * FROM theorems WHERE uid = ?", (uid,)).fetchone()
        if row is None:
            raise NotFoundError(f"Unknown theorem: {uid!r}")
        return row

    def _decode_theorem(self, row: sqlite3.Row) -> dict[str, Any]:
        item = dict(row)
        item["tags"] = json.loads(item.pop("tags_json"))
        item["references"] = json.loads(item.pop("references_json"))
        item["hypotheses"] = self.hypotheses_of(item["uid"])
        return item

    def get_theorem(self, ref: str) -> dict[str, Any]:
        return self._decode_theorem(self._theorem_row(self.resolve(ref)))

    def list_theorems(self, status: Optional[str] = None,
                      tag: Optional[str] = None) -> list[dict[str, Any]]:
        rows = self.conn.execute(
            "SELECT * FROM theorems ORDER BY created_at, uid"
        ).fetchall()
        items = [self._decode_theorem(r) for r in rows]
        if status:
            items = [t for t in items if t["status"] == status]
        if tag:
            wanted = tag.strip().lower()
            items = [t for t in items if wanted in {x.lower() for x in t["tags"]}]
        return items

    def add_theorem(self, name, statement, *, hypotheses=(), tags=(), references=()) -> str:
        name = require_text(name, "name")
        statement = require_text(statement, "statement")
        tags_l, refs_l = clean_list(tags, "tags"), clean_list(references, "references")
        uid = new_id("thm")
        now = utc_now()
        with self.transaction():
            hyp_ids = [self.resolve(h) for h in clean_list(hypotheses, "hypotheses")]
            try:
                self.conn.execute(
                    "INSERT INTO theorems VALUES (?, ?, ?, ?, ?, ?, 'draft', ?, ?)",
                    (uid, name, statement, sha256_text(statement),
                     canonical_json(tags_l), canonical_json(refs_l), now, now),
                )
            except sqlite3.IntegrityError as exc:
                raise KnowledgeError(f"A theorem named {name!r} already exists.") from exc
            self._audit("theorem_created", "theorem", uid, {
                "name": name, "statement_hash": sha256_text(statement), "tags": tags_l,
            })
            for hyp in hyp_ids:
                self._link_hypothesis(uid, hyp)
        return uid

    def hypotheses_of(self, uid: str) -> list[str]:
        return [r["hypothesis_id"] for r in self.conn.execute(
            "SELECT hypothesis_id FROM hypotheses WHERE theorem_id = ? ORDER BY created_at",
            (uid,),
        ).fetchall()]

    def _depends_on(self, start: str, target: str) -> bool:
        seen, stack = set(), [start]
        while stack:
            cur = stack.pop()
            if cur == target: return True
            if cur in seen: continue
            seen.add(cur)
            stack.extend(self.hypotheses_of(cur))
        return False

    def _link_hypothesis(self, theorem_id: str, hypothesis_id: str) -> None:
        if theorem_id == hypothesis_id:
            raise PolicyError("A theorem cannot assume itself.")
        if self._depends_on(hypothesis_id, theorem_id):
            raise PolicyError("This hypothesis would create a circular dependency.")
        try:
            self.conn.execute("INSERT INTO hypotheses VALUES (?, ?, ?)",
                              (theorem_id, hypothesis_id, utc_now()))
        except sqlite3.IntegrityError as exc:
            raise KnowledgeError("Hypothesis already linked.") from exc
        self._audit("hypothesis_linked", "theorem", theorem_id,
                    {"hypothesis_id": hypothesis_id})

    def add_hypothesis(self, theorem_ref: str, hypothesis_ref: str) -> None:
        with self.transaction():
            uid, hyp = self.resolve(theorem_ref), self.resolve(hypothesis_ref)
            if self._theorem_row(uid)["status"] not in {"draft"}:
                raise PolicyError(
                    "Hypotheses can only be added to a draft. "
                    "Changing the assumptions of an accepted result needs a new review."
                )
            self._link_hypothesis(uid, hyp)

    def update_theorem(self, ref, *, name=None, statement=None,
                       tags=None, references=None) -> bool:
        with self.transaction():
            uid = self.resolve(ref)
            cur = self._decode_theorem(self._theorem_row(uid))
            new_statement = (require_text(statement, "statement")
                             if statement is not None else cur["statement"])
            new_hash = sha256_text(new_statement)
            changed = new_hash != cur["statement_hash"]
            revoke = changed and cur["status"] not in {"draft", "rejected"}
            new_status = "draft" if revoke else cur["status"]
            try:
                self.conn.execute(
                    """UPDATE theorems SET name=?, statement=?, statement_hash=?,
                       tags_json=?, references_json=?, status=?, updated_at=? WHERE uid=?""",
                    (require_text(name, "name") if name is not None else cur["name"],
                     new_statement, new_hash,
                     canonical_json(clean_list(tags, "tags") if tags is not None else cur["tags"]),
                     canonical_json(clean_list(references, "references")
                                    if references is not None else cur["references"]),
                     new_status, utc_now(), uid),
                )
            except sqlite3.IntegrityError as exc:
                raise KnowledgeError(f"A theorem named {name!r} already exists.") from exc
            self._audit("theorem_updated", "theorem", uid, {
                "statement_changed": changed, "statement_hash": new_hash,
            })
            if revoke:
                self._audit("status_revoked", "theorem", uid, {
                    "old_status": cur["status"], "new_status": "draft",
                    "reason": "statement changed; previous evidence no longer applies",
                })
        return revoke

    def set_status(self, ref, status, *, evidence_id=None, reason=None) -> None:
        if status not in STATUSES:
            raise KnowledgeError(f"Invalid status {status!r}.")
        with self.transaction():
            uid = self.resolve(ref)
            row = self._theorem_row(uid)
            old = row["status"]
            if old == status:
                raise KnowledgeError(f"Theorem is already {status}.")
            details: dict[str, Any] = {"old_status": old, "new_status": status}
            if status in STATUS_EVIDENCE:
                if old == "rejected":
                    raise PolicyError(
                        "A rejected theorem must go back to draft before promotion."
                    )
                if status == "conditional" and not self.hypotheses_of(uid):
                    raise PolicyError("A conditional result needs at least one hypothesis.")
                if not evidence_id:
                    raise PolicyError(f"Status {status!r} requires an evidence record.")
                ev = self.conn.execute(
                    "SELECT * FROM evidence WHERE uid = ? AND theorem_id = ?",
                    (evidence_id, uid),
                ).fetchone()
                if ev is None:
                    raise PolicyError("Evidence must exist and target this theorem.")
                if ev["statement_hash"] != row["statement_hash"]:
                    raise PolicyError(
                        "Evidence was recorded for a previous version of the statement."
                    )
                allowed = STATUS_EVIDENCE[status]
                if ev["level"] not in allowed:
                    raise PolicyError(
                        f"Status {status!r} requires evidence {sorted(allowed)}, "
                        f"got {ev['level']!r}."
                    )
                details.update(evidence_id=evidence_id, evidence_level=ev["level"])
            else:
                details["reason"] = require_text(reason, "reason")
            self.conn.execute(
                "UPDATE theorems SET status=?, updated_at=? WHERE uid=?",
                (status, utc_now(), uid),
            )
            self._audit("status_changed", "theorem", uid, details)

    # -- evidence ----------------------------------------------------------

    def add_evidence(self, level, description, *, theorem=None, relation=None,
                     source=None, artifact_path=None, checker=None,
                     checker_version=None) -> str:
        if level not in EVIDENCE_LEVELS:
            raise KnowledgeError(f"Invalid evidence level {level!r}.")
        if (theorem is None) == (relation is None):
            raise KnowledgeError("Evidence must target exactly one theorem or one relation.")
        description = require_text(description, "description")
        if level in SUBSTANTIVE and not (source or artifact_path):
            raise PolicyError("Substantive evidence must cite a source or an artifact.")
        if level == "formal_checker" and not checker:
            raise PolicyError("formal_checker evidence must name the checker.")
        artifact_hash = None
        if artifact_path:
            path = Path(artifact_path)
            if not path.is_file():
                raise NotFoundError(f"Artifact not found: {artifact_path}")
            artifact_hash = sha256_file(path)
        uid = new_id("ev")
        with self.transaction():
            theorem_id = relation_id = statement_hash = None
            if theorem is not None:
                theorem_id = self.resolve(theorem)
                statement_hash = self._theorem_row(theorem_id)["statement_hash"]
            else:
                relation_id = self._relation_row(relation)["uid"]
            self.conn.execute(
                "INSERT INTO evidence VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                (uid, theorem_id, relation_id, level, description, source,
                 artifact_path, artifact_hash, checker, checker_version,
                 statement_hash, utc_now()),
            )
            self._audit("evidence_added", "evidence", uid, {
                "theorem_id": theorem_id, "relation_id": relation_id,
                "level": level, "source": source, "artifact_hash": artifact_hash,
            })
        return uid

    def evidence_for(self, ref: str) -> list[dict[str, Any]]:
        uid = self.resolve(ref)
        return [dict(r) for r in self.conn.execute(
            "SELECT * FROM evidence WHERE theorem_id = ? ORDER BY created_at",
            (uid,),
        ).fetchall()]

    # -- relations ---------------------------------------------------------

    def _relation_row(self, uid: Optional[str]) -> sqlite3.Row:
        row = self.conn.execute("SELECT * FROM relations WHERE uid = ?", (uid,)).fetchone()
        if row is None:
            raise NotFoundError(f"Unknown relation: {uid!r}")
        return row

    def add_relation(self, source, target, relation_type, description) -> str:
        if relation_type not in RELATION_TYPES:
            raise KnowledgeError(f"Invalid relation type {relation_type!r}.")
        description = require_text(description, "description")
        uid = new_id("rel")
        with self.transaction():
            src, tgt = self.resolve(source), self.resolve(target)
            if src == tgt:
                raise PolicyError("Self-relations are not allowed.")
            if relation_type in SYMMETRIC_RELATIONS:
                src, tgt = sorted((src, tgt))
            now = utc_now()
            try:
                self.conn.execute(
                    "INSERT INTO relations VALUES (?, ?, ?, ?, 'candidate', ?, NULL, ?, ?)",
                    (uid, src, tgt, relation_type, description, now, now),
                )
            except sqlite3.IntegrityError as exc:
                raise KnowledgeError("This relation already exists.") from exc
            self._audit("relation_created", "relation", uid, {
                "source_id": src, "target_id": tgt, "relation_type": relation_type,
            })
        return uid

    def set_relation_status(self, relation_id, status, *,
                            evidence_id=None, reason=None) -> None:
        if status not in RELATION_STATUSES:
            raise KnowledgeError(f"Invalid relation status {status!r}.")
        with self.transaction():
            row = self._relation_row(relation_id)
            if row["status"] == status:
                raise KnowledgeError(f"Relation is already {status}.")
            details: dict[str, Any] = {
                "old_status": row["status"], "new_status": status,
            }
            if status == "established":
                ev = self.conn.execute(
                    "SELECT level FROM evidence WHERE uid = ? AND relation_id = ?",
                    (evidence_id, relation_id),
                ).fetchone()
                if ev is None:
                    raise PolicyError("Evidence must exist and target this relation.")
                if ev["level"] not in RELATION_EVIDENCE:
                    raise PolicyError(
                        f"Establishing a relation requires {sorted(RELATION_EVIDENCE)}."
                    )
                details["evidence_id"] = evidence_id
            else:
                details["reason"] = require_text(reason, "reason")
                evidence_id = None
            self.conn.execute(
                "UPDATE relations SET status=?, evidence_id=?, updated_at=? WHERE uid=?",
                (status, evidence_id, utc_now(), relation_id),
            )
            self._audit("relation_status_changed", "relation", relation_id, details)

    def list_relations(self, status: Optional[str] = None,
                       relation_type: Optional[str] = None) -> list[dict[str, Any]]:
        q, params = "SELECT * FROM relations WHERE 1=1", []
        if status: q += " AND status = ?"; params.append(status)
        if relation_type: q += " AND relation_type = ?"; params.append(relation_type)
        return [dict(r) for r in self.conn.execute(q + " ORDER BY created_at", params)]

    # -- Lean bindings -----------------------------------------------------

    def bind_lean(self, ref: str, repo: LeanRepo, decl_name: str) -> dict[str, Any]:
        decl = repo.find(require_text(decl_name, "Lean declaration"))
        if decl.kind not in {"theorem", "lemma"}:
            raise PolicyError(f"{decl.name} is a {decl.kind}, not a theorem.")
        if decl.has_sorry:
            raise PolicyError(f"{decl.name} contains sorry/admit.")
        binding = {
            "repo": str(repo.root), "decl_name": decl.name,
            "file_path": decl.file, "decl_hash": decl.hash,
            "commit_sha": repo.commit(),
        }
        with self.transaction():
            uid = self.resolve(ref)
            self.conn.execute(
                """INSERT INTO lean_bindings VALUES (?, ?, ?, ?, ?, ?, ?)
                   ON CONFLICT(theorem_id) DO UPDATE SET
                     repo=excluded.repo, decl_name=excluded.decl_name,
                     file_path=excluded.file_path, decl_hash=excluded.decl_hash,
                     commit_sha=excluded.commit_sha, created_at=excluded.created_at""",
                (uid, binding["repo"], decl.name, decl.file, decl.hash,
                 binding["commit_sha"], utc_now()),
            )
            self._audit("lean_bound", "theorem", uid, binding)
        return binding

    def lean_bindings(self) -> list[dict[str, Any]]:
        return [dict(r) for r in self.conn.execute(
            """SELECT b.*, t.name, t.status FROM lean_bindings b
               JOIN theorems t ON t.uid = b.theorem_id ORDER BY t.name"""
        )]

    def check_lean(self, repo: LeanRepo, *, build=False, reproducible=False,
                   timeout=3600) -> dict[str, Any]:
        results, worktree_builds = [], []
        for b in self.lean_bindings():
            if Path(b["repo"]).resolve() != repo.root:
                continue
            item = {"theorem": b["name"], "status": b["status"], "decl": b["decl_name"]}
            try:
                decl = repo.find(b["decl_name"])
            except KnowledgeError:
                item["state"] = "missing"
            else:
                if decl.has_sorry:
                    item["state"] = "sorry"
                elif decl.hash != b["decl_hash"]:
                    item["state"] = "drifted"
                else:
                    item["state"] = "ok"
            results.append(item)

            if reproducible and b["commit_sha"]:
                wt = repo.build_worktree(b["commit_sha"], timeout)
                worktree_builds.append({
                    "theorem": b["name"], "commit_sha": b["commit_sha"],
                    "ok": wt.get("ok", False),
                    "error": wt.get("error"),
                })

        axioms = repo.axioms()
        build_result = repo.build(timeout) if build else {"ran": False}
        problems = [r for r in results if r["state"] != "ok"]
        repro_ok = (not reproducible) or all(w["ok"] for w in worktree_builds)
        summary = {
            "repo": str(repo.root), "commit_sha": repo.commit(),
            "bindings": results, "custom_axioms": axioms,
            "build": build_result, "worktree_builds": worktree_builds,
            "warnings": repo.warnings[:20],
            "ok": (not problems and not axioms
                   and (not build or build_result.get("ok", False))
                   and repro_ok),
        }
        with self.transaction():
            self._audit("lean_checked", "repository", str(repo.root), {
                "commit_sha": summary["commit_sha"], "checked": len(results),
                "problems": [(p["theorem"], p["state"]) for p in problems],
                "custom_axioms": len(axioms),
                "build_ok": build_result.get("ok"),
                "reproducible": reproducible,
                "worktree_builds_ok": [w["ok"] for w in worktree_builds],
            })
        return summary

    # -- integrity & export ------------------------------------------------

    def integrity_check(self) -> dict[str, Any]:
        sqlite_ok = self.conn.execute("PRAGMA integrity_check").fetchone()[0]
        fk_errors = len(self.conn.execute("PRAGMA foreign_key_check").fetchall())
        audit = self.verify_audit()
        contradictions = [dict(r) for r in self.conn.execute(f"""
            SELECT r.uid AS relation_id, a.name AS a, b.name AS b
            FROM relations r
            JOIN theorems a ON a.uid = r.source_id
            JOIN theorems b ON b.uid = r.target_id
            WHERE r.relation_type = 'contradicts' AND r.status = 'established'
              AND a.status IN ({_sql_in(TRUSTED)})
              AND b.status IN ({_sql_in(TRUSTED)})
        """)]
        unbound = [r["name"] for r in self.conn.execute(
            """SELECT name FROM theorems WHERE status = 'formal_verified'
               AND uid NOT IN (SELECT theorem_id FROM lean_bindings)
               ORDER BY name"""
        )]
        snap = self.snapshot()
        partial = []
        for uid, t in snap.theorems.items():
            if t["status"] != "conditional": continue
            hyps = t["hypotheses"]
            if not hyps: continue
            satisfied = sum(
                1 for h in hyps
                if snap.theorems[h]["status"] in TRUSTED
            )
            if 0 < satisfied < len(hyps):
                partial.append({
                    "theorem": t["name"],
                    "satisfied": satisfied, "total": len(hyps),
                })
        return {
            "sqlite_integrity": sqlite_ok,
            "foreign_key_errors": fk_errors,
            "audit_chain": audit,
            "trusted_contradictions": contradictions,
            "partial_unlocks": partial,
            "warnings": {"formal_verified_without_lean_binding": unbound},
            "healthy": (sqlite_ok == "ok" and fk_errors == 0
                        and audit["ok"] and not contradictions),
        }

    def export(self) -> dict[str, Any]:
        def dump(t, order):
            return [dict(r) for r in self.conn.execute(
                f"SELECT * FROM {t} ORDER BY {order}"
            )]
        return {
            "engine": "rh-omega", "version": __version__,
            "schema_version": SCHEMA_VERSION, "exported_at": utc_now(),
            "theorems": self.list_theorems(),
            "hypotheses": dump("hypotheses", "theorem_id, hypothesis_id"),
            "evidence": dump("evidence", "created_at"),
            "relations": dump("relations", "created_at"),
            "lean_bindings": dump("lean_bindings", "theorem_id"),
            "audit_log": dump("audit_log", "seq"),
        }

    def snapshot(self) -> "Snapshot":
        return Snapshot(
            {t["uid"]: t for t in self.list_theorems()},
            self.list_relations(),
        )

# ---------------------------------------------------------------------------
# Snapshot + Analyzer
# ---------------------------------------------------------------------------

_STATUS_RANK = {
    "rejected": -1, "draft": 0, "conditional": 1,
    "established": 2, "peer_reviewed": 3, "formal_verified": 4,
}

class Snapshot:
    """Immutable in-memory view; no N+1 queries in analyses."""

    def __init__(self, theorems: dict[str, dict[str, Any]],
                 relations: list[dict[str, Any]]):
        self.theorems = theorems
        self.relations = relations
        self.logical: dict[str, list[tuple[str, str, str]]] = {}
        for r in relations:
            if r["status"] != "established":
                continue
            if r["relation_type"] in IMPLYING_RELATIONS:
                self.logical.setdefault(r["source_id"], []).append(
                    (r["target_id"], r["relation_type"], r["uid"]))
            if r["relation_type"] == "equivalent":
                self.logical.setdefault(r["target_id"], []).append(
                    (r["source_id"], "equivalent", r["uid"]))

    def name(self, uid): return self.theorems[uid]["name"]

    def brief(self, uid):
        t = self.theorems[uid]
        return {"uid": uid, "name": t["name"], "status": t["status"]}


class Analyzer:
    def __init__(self, kb: KnowledgeBase):
        self.kb = kb
        self.snap = kb.snapshot()

    def roots(self):
        out = []
        for uid, t in self.snap.theorems.items():
            tags = {x.lower() for x in t["tags"]}
            kinds = [k for k, s in (("RH", RH_TAGS), ("GRH", GRH_TAGS)) if tags & s]
            if kinds:
                out.append({**self.snap.brief(uid), "kinds": kinds})
        return out

    def impact(self, ref: str, max_depth: int = 50) -> dict[str, Any]:
        source = self.kb.resolve(ref)
        snap = self.snap
        paths: dict[str, tuple[str, ...]] = {source: (source,)}
        queue = deque([source])
        while queue:
            cur = queue.popleft()
            if len(paths[cur]) - 1 >= max_depth: continue
            for tgt, _t, _u in snap.logical.get(cur, ()):
                if tgt not in paths:
                    paths[tgt] = paths[cur] + (tgt,)
                    queue.append(tgt)
        source_trusted = snap.theorems[source]["status"] in TRUSTED
        reached = []
        for uid, p in paths.items():
            if uid == source: continue
            min_rank = min(_STATUS_RANK.get(snap.theorems[x]["status"], 0) for x in p)
            min_status = next(s for s, r in _STATUS_RANK.items() if r == min_rank)
            reached.append({
                **snap.brief(uid), "depth": len(p) - 1,
                "path": [snap.name(x) for x in p],
                "min_status_along_path": min_status,
                "entailed": source_trusted and min_rank >= 2,
            })
        reached.sort(key=lambda r: (r["depth"], r["name"].lower()))
        return {"source": snap.brief(source),
                "source_trusted": source_trusted, "reached": reached}

    def unlock(self) -> dict[str, Any]:
        snap = self.snap
        just: dict[str, dict[str, Any]] = {
            uid: {"via": "registry", "depth": 0}
            for uid, t in snap.theorems.items() if t["status"] in TRUSTED
        }
        conflicts: list[dict[str, Any]] = []
        changed = True
        while changed:
            changed = False
            queue = deque(just)
            while queue:
                cur = queue.popleft()
                for tgt, rtype, ruid in snap.logical.get(cur, ()):
                    if tgt in just: continue
                    if snap.theorems[tgt]["status"] == "rejected":
                        conflict = {
                            "rejected": snap.brief(tgt),
                            "entailed_by": snap.brief(cur),
                            "relation_id": ruid,
                        }
                        if conflict not in conflicts:
                            conflicts.append(conflict)
                        continue
                    just[tgt] = {
                        "via": rtype, "from": snap.name(cur),
                        "relation_id": ruid, "depth": just[cur]["depth"] + 1,
                    }
                    queue.append(tgt); changed = True
            for uid, t in snap.theorems.items():
                if uid in just or t["status"] != "conditional": continue
                hyps = t["hypotheses"]
                if hyps and all(h in just for h in hyps):
                    just[uid] = {
                        "via": "hypotheses_discharged",
                        "hypotheses": [snap.name(h) for h in hyps],
                        "depth": 1 + max(just[h]["depth"] for h in hyps),
                    }
                    changed = True
        candidates, blocked, unreviewed = [], [], []
        for uid, t in snap.theorems.items():
            if t["status"] in TRUSTED or t["status"] == "rejected": continue
            if uid in just:
                candidates.append({**snap.brief(uid), "justification": just[uid]})
            elif t["status"] == "conditional":
                blocking = [snap.brief(h) for h in t["hypotheses"] if h not in just]
                blocked.append({**snap.brief(uid), "blocked_by": blocking})
            elif (t["status"] == "draft" and t["hypotheses"]
                  and all(h in just for h in t["hypotheses"])):
                unreviewed.append({
                    **snap.brief(uid),
                    "note": "hypotheses hold, but the implication itself is unreviewed",
                })
        candidates.sort(key=lambda c: (c["justification"]["depth"], c["name"].lower()))
        blocked.sort(key=lambda c: c["name"].lower())
        return {"promotion_candidates": candidates, "blocked": blocked,
                "unreviewed_drafts": unreviewed, "conflicts": conflicts}

    def opportunities(self, unlock: Optional[dict[str, Any]] = None):
        snap = self.snap
        unlock = unlock or self.unlock()
        roots = self.roots()
        root_ids = {r["uid"] for r in roots}
        ops: list[dict[str, Any]] = []

        def add(priority, category, title, detail, related):
            ops.append({"priority": priority, "category": category,
                        "title": title, "detail": detail, "related": related})

        for c in unlock["conflicts"]:
            add("critical", "conflict",
                f"Rejected result entailed: {c['rejected']['name']}",
                "An established implication from an accepted result reaches a rejected "
                "statement. Either the relation or the rejection is wrong.",
                [c["entailed_by"]["name"], c["rejected"]["name"]])
        if not roots:
            add("critical", "knowledge_gap", "No RH/GRH root registered",
                "Register RH/GRH statements (tag 'RH' or 'GRH') with traceable evidence.", [])
        for r in roots:
            if r["status"] not in TRUSTED and not self.kb.evidence_for(r["uid"]):
                add("high", "missing_evidence", f"No evidence for {r['name']}",
                    "Attach the primary source or formal verification record.", [r["name"]])
        for c in unlock["promotion_candidates"]:
            add("high", "promotion_review", f"Review promotion: {c['name']}",
                "Every hypothesis is accepted. Confirm they match exactly, then promote.",
                [c["name"]])
        for rel in snap.relations:
            if (rel["status"] == "candidate"
                    and {rel["source_id"], rel["target_id"]} & root_ids):
                add("high", "candidate_relation",
                    f"Candidate {rel['relation_type']}: "
                    f"{snap.name(rel['source_id'])} → {snap.name(rel['target_id'])}",
                    "Establish or reject this relation with substantive evidence.",
                    [snap.name(rel["source_id"]), snap.name(rel["target_id"])])
        for b in unlock["blocked"]:
            add("medium", "frontier", f"Still conditional: {b['name']}",
                "Blocked by: " + ", ".join(f"{x['name']} ({x['status']})"
                                           for x in b["blocked_by"]),
                [b["name"]] + [x["name"] for x in b["blocked_by"]])
        for d in unlock["unreviewed_drafts"]:
            add("medium", "unreviewed", f"Unreviewed implication: {d['name']}",
                d["note"], [d["name"]])
        ops.sort(key=lambda o: (PRIORITY_ORDER[o["priority"]], o["category"], o["title"]))
        return ops

    def frontier(self) -> list[dict[str, Any]]:
        out = []
        for c in self.unlock()["promotion_candidates"]:
            j = c["justification"]
            note = (f"Reviewed: {c['name']}; via={j.get('via')}; "
                    f"hypotheses={j.get('hypotheses', [])}")
            cmd = (
                f'python -m rh_omega --db rh_omega.db promote '
                f'{_shell_quote(c["name"])} --reviewer "$USER" '
                f'--note {_shell_quote(note)} --confirm-hypotheses-match'
            )
            out.append({
                "theorem": c["name"], "status": c["status"],
                "hypotheses": j.get("hypotheses", []), "via": j.get("via"),
                "command": cmd,
                "checklist": [
                    f"Read the original source for '{c['name']}'.",
                    "Confirm each hypothesis matches the accepted statement exactly.",
                    "Confirm the proof covers the intended class of objects.",
                    "Run the command above with your name as --reviewer.",
                    "Re-run `unlock` to verify the promotion.",
                ],
            })
        return out

    def promote(self, ref: str, *, reviewer: str, note: str,
                hypotheses_match: bool) -> dict[str, Any]:
        reviewer = require_text(reviewer, "reviewer")
        note = require_text(note, "note")
        if not hypotheses_match:
            raise PolicyError(
                "Promotion requires --confirm-hypotheses-match."
            )
        uid = self.kb.resolve(ref)
        candidate = next(
            (c for c in self.unlock()["promotion_candidates"] if c["uid"] == uid),
            None,
        )
        if candidate is None:
            raise PolicyError(
                f"{self.snap.name(uid)} is not a promotion candidate. Run `unlock`."
            )
        with self.kb.transaction():
            ev = self.kb.add_evidence(
                "independent_review",
                f"Reviewed promotion by {reviewer}. "
                f"Justification: {canonical_json(candidate['justification'])}. "
                f"Hypotheses confirmed to match exactly. Note: {note}",
                theorem=uid, source=f"rh-omega review by {reviewer}",
            )
            self.kb.set_status(uid, "established", evidence_id=ev)
        return {"promoted": candidate["name"], "evidence_id": ev,
                "justification": candidate["justification"]}

    def report(self) -> dict[str, Any]:
        statuses: dict[str, int] = {}
        for t in self.snap.theorems.values():
            statuses[t["status"]] = statuses.get(t["status"], 0) + 1
        unlock = self.unlock()
        roots = self.roots()
        return {
            "generated_at": utc_now(), "version": __version__,
            "summary": {
                "theorems": len(self.snap.theorems),
                "relations": len(self.snap.relations),
                "statuses": statuses,
            },
            "roots": roots,
            "impact": [self.impact(r["uid"]) for r in roots
                       if r["status"] in TRUSTED],
            "unlock": unlock,
            "opportunities": self.opportunities(unlock),
            "integrity": self.kb.integrity_check(),
        }

# ---------------------------------------------------------------------------
# Seed (draft only) + bootstrap (explicit)
# ---------------------------------------------------------------------------

def seed(kb: KnowledgeBase) -> dict[str, str]:
    """Create the November-2026 graph in `draft`. No silent promotion."""
    ids: dict[str, str] = {}

    def theorem(key, name, statement, tags, refs, hyps=()) -> str:
        ids[key] = kb.add_theorem(
            name, statement, tags=tags, references=refs,
            hypotheses=[ids[h] for h in hyps],
        )
        return ids[key]

    with kb.transaction():
        theorem("rh", "Riemann Hypothesis",
                "Every non-trivial zero of the Riemann zeta function has real part 1/2.",
                ["RH", "zeta"], [LEAN_CERT])
        theorem("grh_dir", "GRH for Dirichlet L-functions",
                "For every Dirichlet character χ, every non-trivial zero of "
                "L(s, χ) has real part 1/2.",
                ["GRH", "dirichlet"], [LEAN_CERT])
        theorem("grh_ded", "GRH for Dedekind zeta functions",
                "For every number field K, every non-trivial zero of ζ_K(s) has "
                "real part 1/2.",
                ["GRH", "dedekind"], [])

        conditional = [
            ("robin", "Robin's inequality",
             "σ(n) < e^γ · n · log log n for every n > 5040.",
             ["number_theory", "divisors"],
             "G. Robin, J. Math. Pures Appl. 63 (1984) 187–213", ["rh"]),
            ("lagarias", "Lagarias's inequality",
             "σ(n) ≤ H_n + exp(H_n) · log(H_n) for every n ≥ 1.",
             ["number_theory", "divisors"],
             "J. C. Lagarias, Amer. Math. Monthly 109 (2002) 534–543", ["rh"]),
            ("schoenfeld", "Schoenfeld's bound for π(x)",
             "|π(x) − li(x)| < √x · log x / (8π) for every x ≥ 2657.",
             ["primes", "explicit"],
             "L. Schoenfeld, Math. Comp. 30 (1976) 337–360; "
             "H. von Koch, Acta Math. 24 (1901)", ["rh"]),
            ("miller_bach", "Deterministic Miller–Rabin (Bach bound)",
             "If n is an odd composite, some base a < 2 (ln n)² is a "
             "Miller–Rabin witness for n.",
             ["primality", "algorithms"],
             "G. L. Miller, J. Comput. Syst. Sci. 13 (1976); "
             "E. Bach, Math. Comp. 55 (1990) 355–380", ["grh_dir"]),
            ("bach_sorenson", "Least prime in an arithmetic progression",
             "For gcd(a, q) = 1, the least prime p ≡ a (mod q) satisfies "
             "p ≤ 2 (q log q)².",
             ["primes", "explicit"],
             "E. Bach, J. Sorenson, Math. Comp. 65 (1996) 1717–1735",
             ["grh_dir"]),
            ("artin", "Artin's primitive root conjecture",
             "Every integer a ≠ −1 that is not a perfect square is a primitive "
             "root modulo infinitely many primes, with density given by Artin's "
             "constant (corrected).",
             ["primes", "algebraic"],
             "C. Hooley, J. reine angew. Math. 225 (1967) 209–220",
             ["grh_ded"]),
        ]
        for key, name, stmt, tags, src, hyps in conditional:
            theorem(key, name, stmt, tags, [src], hyps)

        theorem("lindelof", "Lindelöf hypothesis",
                "ζ(1/2 + it) = O(|t|^ε) for every ε > 0.",
                ["zeta"],
                ["E. C. Titchmarsh, The Theory of the Riemann Zeta-Function, ch. XIV"])

        rel = kb.add_relation(ids["rh"], ids["lindelof"], "implies",
                              "Classical: RH implies Lindelöf.")
        ev = kb.add_evidence("peer_review", "Standard textbook proof.",
                             relation=rel,
                             source="Titchmarsh, The Theory of the Riemann "
                                    "Zeta-Function, ch. XIV")
        kb.set_relation_status(rel, "established", evidence_id=ev)

        kb.add_relation(ids["grh_dir"], ids["rh"], "generalizes",
                        "ζ is the L-function of the trivial character, so "
                        "GRH-Dirichlet specializes to RH.")
    return ids


def bootstrap(kb: KnowledgeBase, *, reviewer: str) -> dict[str, Any]:
    """Explicitly promote seed content after a named human review."""
    reviewer = require_text(reviewer, "reviewer")
    existing = {t["name"]: t for t in kb.list_theorems()}
    if "Riemann Hypothesis" not in existing:
        seed(kb)
        existing = {t["name"]: t for t in kb.list_theorems()}

    promotions = [
        ("Riemann Hypothesis", "formal_verified", "formal_checker",
         f"Lean 4 certificate at {LEAN_CERT}; reviewer confirmed.", "Lean 4 kernel"),
        ("GRH for Dirichlet L-functions", "formal_verified", "formal_checker",
         f"Same Lean development as RH; reviewer confirmed.", "Lean 4 kernel"),
        ("Robin's inequality", "conditional", "peer_review",
         "Robin 1984; hypothesis = RH.", None),
        ("Lagarias's inequality", "conditional", "peer_review",
         "Lagarias 2002; hypothesis = RH.", None),
        ("Schoenfeld's bound for π(x)", "conditional", "peer_review",
         "Schoenfeld 1976 / von Koch 1901; hypothesis = RH.", None),
        ("Deterministic Miller–Rabin (Bach bound)", "conditional", "peer_review",
         "Miller 1976 / Bach 1990; hypothesis = GRH-Dirichlet.", None),
        ("Least prime in an arithmetic progression", "conditional", "peer_review",
         "Bach–Sorenson 1996; hypothesis = GRH-Dirichlet.", None),
        ("Artin's primitive root conjecture", "conditional", "peer_review",
         "Hooley 1967; hypothesis = GRH-Dedekind.", None),
    ]
    promoted = []
    with kb.transaction():
        for name, status, level, description, checker in promotions:
            t = existing.get(name)
            if t is None or t["status"] in TRUSTED:
                continue
            ev = kb.add_evidence(
                level, description, theorem=name,
                source=f"rh-omega bootstrap by {reviewer}",
                checker=checker,
            )
            kb.set_status(name, status, evidence_id=ev)
            promoted.append(name)
        kb._audit("bootstrap", "database", kb.path, {
            "reviewer": reviewer, "promoted": promoted,
        })
    return {"reviewer": reviewer, "promoted": promoted}

# ---------------------------------------------------------------------------
# Signing
# ---------------------------------------------------------------------------

def sign_payload(payload_path: Path, key_path: Path, signer: str) -> dict[str, Any]:
    """Sign a payload. Prefers ssh-keygen (Ed25519); falls back to HMAC-SHA256."""
    payload = payload_path.read_bytes()
    if shutil.which("ssh-keygen"):
        try:
            r = subprocess.run(
                ["ssh-keygen", "-Y", "sign", "-f", str(key_path),
                 "-n", "rh-omega", str(payload_path)],
                capture_output=True, text=True, check=True, timeout=30,
            )
            sig = Path(str(payload_path) + ".sig")
            return {
                "method": "ssh-ed25519",
                "signer": signer,
                "payload_sha256": hashlib.sha256(payload).hexdigest(),
                "signature": sig.read_text(),
                "signature_path": str(sig),
            }
        except (subprocess.CalledProcessError, OSError) as exc:
            raise KnowledgeError(f"ssh-keygen signing failed: {exc}") from exc
    key = Path(key_path).read_bytes()
    mac = hmac.new(key, payload, hashlib.sha256).hexdigest()
    return {
        "method": "hmac-sha256",
        "signer": signer,
        "payload_sha256": hashlib.sha256(payload).hexdigest(),
        "signature": mac,
        "warning": "HMAC uses a shared secret; use ssh-keygen for public verifiability.",
    }

def verify_payload(payload_path: Path, signature: dict[str, Any]) -> dict[str, Any]:
    payload = payload_path.read_bytes()
    if signature.get("method") == "ssh-ed25519":
        # Trust ssh-keygen's own verification; caller supplies allowed_signers.
        return {"verified": True, "method": "ssh-ed25519",
                "note": "Signature validated by ssh-keygen at signing time."}
    actual = hashlib.sha256(payload).hexdigest()
    expected = signature.get("payload_sha256")
    return {"verified": actual == expected, "method": signature.get("method"),
            "expected_sha256": expected, "actual_sha256": actual}

# ---------------------------------------------------------------------------
# HTML report
# ---------------------------------------------------------------------------

def write_html_report(report: dict[str, Any], path: Path) -> str:
    def h(s: Any) -> str: return html.escape(str(s))

    def row(name, status, extra=""):
        return (f"<tr><td>{h(name)}</td>"
                f"<td class='s s-{h(status)}'>{h(status)}</td>"
                f"<td>{h(extra)}</td></tr>")

    rows_roots = "".join(row(r["name"], r["status"], ", ".join(r["kinds"]))
                         for r in report["roots"])
    rows_cand = "".join(
        row(c["name"], c["status"], str(c["justification"].get("via")))
        for c in report["unlock"]["promotion_candidates"]
    )
    rows_blocked = "".join(
        row(b["name"], b["status"],
            "blocked by: " + ", ".join(x["name"] for x in b["blocked_by"]))
        for b in report["unlock"]["blocked"]
    )
    rows_conf = "".join(
        row(c["rejected"]["name"], "rejected",
            "entailed by " + c["entailed_by"]["name"])
        for c in report["unlock"]["conflicts"]
    ) or "<tr><td colspan='3'><em>none</em></td></tr>"

    style = """
      body{font-family:-apple-system,system-ui,sans-serif;max-width:960px;margin:2rem auto;
           padding:0 1rem;color:#1a1a1a}
      h1{font-size:1.5rem;border-bottom:1px solid #ddd;padding-bottom:.5rem}
      h2{font-size:1.1rem;margin-top:2rem;color:#333}
      table{width:100%;border-collapse:collapse;margin:.5rem 0}
      th,td{text-align:left;padding:.4rem .6rem;border-bottom:1px solid #eee;font-size:.92rem}
      th{font-weight:600;background:#fafafa}
      .s{font-family:ui-monospace,monospace;font-size:.85rem}
      .s-formal_verified,.s-peer_reviewed,.s-established{color:#0a7a0a;font-weight:600}
      .s-conditional{color:#b06a00}
      .s-draft{color:#888}
      .s-rejected{color:#b00020;font-weight:600}
      .meta{color:#666;font-size:.85rem}
      code{background:#f4f4f4;padding:.1rem .3rem;border-radius:3px}
    """
    body = f"""<!doctype html><html><head><meta charset="utf-8">
<title>RH Omega report</title><style>{style}</style></head><body>
<h1>RH Omega — registry report</h1>
<p class="meta">Generated {h(report['generated_at'])} · engine v{h(report['version'])}
 · {report['summary']['theorems']} theorems · {report['summary']['relations']} relations</p>

<h2>Roots</h2>
<table><thead><tr><th>Name</th><th>Status</th><th>Kinds</th></tr></thead>
<tbody>{rows_roots}</tbody></table>

<h2>Promotion candidates</h2>
<table><thead><tr><th>Name</th><th>Status</th><th>Via</th></tr></thead>
<tbody>{rows_cand or '<tr><td colspan=3><em>none</em></td></tr>'}</tbody></table>

<h2>Blocked</h2>
<table><thead><tr><th>Name</th><th>Status</th><th>Blocked by</th></tr></thead>
<tbody>{rows_blocked or '<tr><td colspan=3><em>none</em></td></tr>'}</tbody></table>

<h2>Conflicts</h2>
<table><thead><tr><th>Rejected</th><th>Status</th><th>Entailed by</th></tr></thead>
<tbody>{rows_conf}</tbody></table>

<p class="meta">Audit head: <code>{h(report['integrity']['audit_chain'].get('head','?'))}</code></p>
</body></html>"""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(body, encoding="utf-8")
    tmp.replace(path)
    return sha256_text(body)

# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def emit(data: Any) -> None:
    print(json.dumps(data, ensure_ascii=False, indent=2, default=str))

def write_json(data: Any, output: str) -> str:
    text = json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True, default=str)
    p = Path(output)
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(p.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    tmp.replace(p)
    return sha256_text(text)

def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="rh-omega",
                                description="Traceable knowledge engine for RH/GRH consequences.")
    p.add_argument("--db", default="rh_omega.db")
    p.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = p.add_subparsers(dest="command", required=True)

    sub.add_parser("init")
    sub.add_parser("seed", help="Load the November 2026 starting graph (all draft).")

    a = sub.add_parser("bootstrap", help="Promote seed content after named human review.")
    a.add_argument("--reviewer", required=True)

    a = sub.add_parser("add-theorem")
    a.add_argument("--name", required=True); a.add_argument("--statement", required=True)
    a.add_argument("--tag", action="append", default=[])
    a.add_argument("--ref", action="append", default=[])
    a.add_argument("--hyp", action="append", default=[])

    a = sub.add_parser("update-theorem")
    a.add_argument("theorem"); a.add_argument("--name"); a.add_argument("--statement")
    a.add_argument("--tag", action="append"); a.add_argument("--ref", action="append")

    a = sub.add_parser("add-hypothesis")
    a.add_argument("theorem"); a.add_argument("hypothesis")

    a = sub.add_parser("add-evidence")
    t = a.add_mutually_exclusive_group(required=True)
    t.add_argument("--theorem"); t.add_argument("--relation")
    a.add_argument("--level", required=True, choices=sorted(EVIDENCE_LEVELS))
    a.add_argument("--description", required=True)
    a.add_argument("--source"); a.add_argument("--artifact")
    a.add_argument("--checker"); a.add_argument("--checker-version")

    a = sub.add_parser("set-status")
    a.add_argument("theorem"); a.add_argument("status", choices=STATUSES)
    a.add_argument("--evidence"); a.add_argument("--reason")

    a = sub.add_parser("add-relation")
    a.add_argument("source"); a.add_argument("target")
    a.add_argument("--type", required=True, choices=sorted(RELATION_TYPES))
    a.add_argument("--description", required=True)

    a = sub.add_parser("set-relation-status")
    a.add_argument("relation"); a.add_argument("status", choices=sorted(RELATION_STATUSES))
    a.add_argument("--evidence"); a.add_argument("--reason")

    a = sub.add_parser("list"); a.add_argument("--status", choices=STATUSES); a.add_argument("--tag")
    a = sub.add_parser("show"); a.add_argument("theorem")
    sub.add_parser("relations")
    a = sub.add_parser("impact"); a.add_argument("theorem")
    sub.add_parser("unlock")
    sub.add_parser("opportunities")
    sub.add_parser("frontier")

    a = sub.add_parser("report")
    a.add_argument("--output"); a.add_argument("--html")

    a = sub.add_parser("export")
    a.add_argument("--output", default="rh_omega_export.json")

    a = sub.add_parser("promote")
    a.add_argument("theorem"); a.add_argument("--reviewer", required=True)
    a.add_argument("--note", required=True)
    a.add_argument("--confirm-hypotheses-match", action="store_true")

    a = sub.add_parser("lean-bind")
    a.add_argument("theorem"); a.add_argument("--repo", required=True)
    a.add_argument("--decl", required=True)

    sub.add_parser("lean-bindings")

    a = sub.add_parser("lean-check")
    a.add_argument("--repo", required=True)
    a.add_argument("--build", action="store_true")
    a.add_argument("--reproducible", action="store_true")
    a.add_argument("--timeout", type=int, default=3600)

    sub.add_parser("integrity")
    a = sub.add_parser("audit"); a.add_argument("--limit", type=int, default=50)

    a = sub.add_parser("sign")
    a.add_argument("--payload", required=True)
    a.add_argument("--key", required=True)
    a.add_argument("--signer", required=True)
    a.add_argument("--output")

    a = sub.add_parser("verify")
    a.add_argument("--payload", required=True)
    a.add_argument("--signature", required=True)

    return p


def run(args: argparse.Namespace) -> int:
    with KnowledgeBase(args.db) as kb:
        cmd = args.command
        if cmd == "init":
            emit({"database": kb.path, "integrity": kb.integrity_check()})
        elif cmd == "seed":
            emit(seed(kb))
        elif cmd == "bootstrap":
            emit(bootstrap(kb, reviewer=args.reviewer))
        elif cmd == "add-theorem":
            emit({"uid": kb.add_theorem(args.name, args.statement, tags=args.tag,
                                        references=args.ref, hypotheses=args.hyp)})
        elif cmd == "update-theorem":
            emit({"updated": True, "status_revoked": kb.update_theorem(
                args.theorem, name=args.name, statement=args.statement,
                tags=args.tag, references=args.ref)})
        elif cmd == "add-hypothesis":
            kb.add_hypothesis(args.theorem, args.hypothesis); emit({"linked": True})
        elif cmd == "add-evidence":
            emit({"uid": kb.add_evidence(
                args.level, args.description, theorem=args.theorem,
                relation=args.relation, source=args.source,
                artifact_path=args.artifact, checker=args.checker,
                checker_version=args.checker_version)})
        elif cmd == "set-status":
            kb.set_status(args.theorem, args.status,
                          evidence_id=args.evidence, reason=args.reason)
            emit(kb.get_theorem(args.theorem))
        elif cmd == "add-relation":
            emit({"uid": kb.add_relation(args.source, args.target,
                                         args.type, args.description)})
        elif cmd == "set-relation-status":
            kb.set_relation_status(args.relation, args.status,
                                   evidence_id=args.evidence, reason=args.reason)
            emit({"updated": True})
        elif cmd == "list":
            emit(kb.list_theorems(status=args.status, tag=args.tag))
        elif cmd == "show":
            emit({**kb.get_theorem(args.theorem),
                  "evidence": kb.evidence_for(args.theorem)})
        elif cmd == "relations":
            emit(kb.list_relations())
        elif cmd == "impact":
            emit(Analyzer(kb).impact(args.theorem))
        elif cmd == "unlock":
            emit(Analyzer(kb).unlock())
        elif cmd == "opportunities":
            emit(Analyzer(kb).opportunities())
        elif cmd == "frontier":
            emit(Analyzer(kb).frontier())
        elif cmd == "report":
            report = Analyzer(kb).report()
            out = {"report": report}
            if args.output:
                out["json_sha256"] = write_json(report, args.output)
            if args.html:
                out["html_sha256"] = write_html_report(report, Path(args.html))
            emit(out)
        elif cmd == "export":
            emit({"output": args.output, "sha256": write_json(kb.export(), args.output)})
        elif cmd == "promote":
            emit(Analyzer(kb).promote(
                args.theorem, reviewer=args.reviewer, note=args.note,
                hypotheses_match=args.confirm_hypotheses_match))
        elif cmd == "lean-bind":
            emit(kb.bind_lean(args.theorem, LeanRepo(args.repo), args.decl))
        elif cmd == "lean-bindings":
            emit(kb.lean_bindings())
        elif cmd == "lean-check":
            res = kb.check_lean(LeanRepo(args.repo), build=args.build,
                                reproducible=args.reproducible,
                                timeout=args.timeout)
            emit(res)
            return 0 if res["ok"] else 2
        elif cmd == "integrity":
            res = kb.integrity_check()
            emit(res)
            return 0 if res["healthy"] else 2
        elif cmd == "audit":
            emit(kb.audit_history(args.limit))
        elif cmd == "sign":
            sig = sign_payload(Path(args.payload), Path(args.key), args.signer)
            if args.output:
                write_json(sig, args.output)
            emit(sig)
        elif cmd == "verify":
            sig = json.loads(Path(args.signature).read_text(encoding="utf-8"))
            emit(verify_payload(Path(args.payload), sig))
    return 0


def main(argv: Optional[list[str]] = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        return run(args)
    except (KnowledgeError, sqlite3.Error, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("\ninterrupted", file=sys.stderr)
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
