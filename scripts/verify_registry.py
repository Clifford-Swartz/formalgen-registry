"""Deterministic Lean 4.12 + axiom-audit verifier for the FormalGen Open Physics Registry."""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from formalgen import verification
from formalgen.lean_static import ALLOWED_AXIOMS

SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9_]{2,63}$")


def validate_metadata(mech_dir: Path) -> dict:
    meta_path = mech_dir / "metadata.json"
    if not meta_path.is_file():
        raise ValueError(f"{mech_dir.name}: missing metadata.json")
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    slug = str(meta.get("slug", "")).strip()
    if slug != mech_dir.name or not SLUG_RE.match(slug):
        raise ValueError(f"{mech_dir.name}: metadata.slug must match folder name ({SLUG_RE.pattern})")
    title = str(meta.get("title", "")).strip()
    if len(title) < 6:
        raise ValueError(f"{mech_dir.name}: metadata.title must be at least 6 characters")
    paper_url = str(meta.get("paper_url", "")).strip()
    if not (paper_url.startswith("https://") or paper_url.startswith("http://")):
        raise ValueError(f"{mech_dir.name}: metadata.paper_url must be a valid HTTP(S) URL")
    rep = str(meta.get("representation", "static_maps")).strip()
    if rep not in ("static_maps", "continuous_chain"):
        raise ValueError(f"{mech_dir.name}: representation must be 'static_maps' or 'continuous_chain'")
    return meta


def verify_mechanism(mech_dir: Path, out_root: Path) -> dict:
    started = time.perf_counter()
    meta = validate_metadata(mech_dir)
    slug = meta["slug"]
    rep = meta["representation"]

    cand_path = mech_dir / "candidate.json"
    ref_path = mech_dir / "reference.json"
    proofs_path = mech_dir / "proofs.json"
    if not cand_path.is_file() or not ref_path.is_file():
        raise ValueError(f"{slug}: candidate.json and reference.json are required")

    candidate = json.loads(cand_path.read_text(encoding="utf-8"))
    reference = json.loads(ref_path.read_text(encoding="utf-8"))
    proofs = json.loads(proofs_path.read_text(encoding="utf-8")) if proofs_path.is_file() else None

    objects = candidate.get("objects", [])
    maps = candidate.get("maps", [])
    if not isinstance(objects, list) or len(objects) < 3:
        raise ValueError(f"{slug}: candidate.json must define at least 3 typed objects")
    if not isinstance(maps, list) or len(maps) < 2:
        raise ValueError(f"{slug}: candidate.json must define at least 2 physical maps")

    source = {
        "slug": slug,
        "paper_url": meta["paper_url"],
        "paper_citation": meta.get("paper_citation", ""),
    }

    out_dir = out_root / slug
    out_dir.mkdir(parents=True, exist_ok=True)
    result = verification.verify(candidate, reference, source, rep, out_dir, proofs=proofs)
    if result.get("status") != "passed":
        errs = result.get("errors") or []
        cert = result.get("certificate") or {}
        detail = "; ".join(str(e) for e in errs[:3]) or cert.get("stderr") or cert.get("stdout") or "Lean verification failed"
        raise RuntimeError(f"{slug}: verification status={result.get('status')}: {detail[:1200]}")

    verification.accepted(result, candidate, reference, source)
    cert = result["certificate"]
    axioms_used = sorted({ax for vals in cert.get("axioms", {}).values() for ax in vals})
    disallowed = set(axioms_used) - set(ALLOWED_AXIOMS)
    if disallowed:
        raise RuntimeError(f"{slug}: disallowed Lean axioms detected: {sorted(disallowed)}")

    elapsed = round(time.perf_counter() - started, 2)
    return {
        "slug": slug,
        "title": meta["title"],
        "paper_url": meta["paper_url"],
        "representation": rep,
        "objects": len(objects),
        "maps": len(maps),
        "declarations": len(cert.get("axioms", {})),
        "theorems": len(cert.get("theorems", [])),
        "axioms_used": axioms_used,
        "certificate_sha256": cert.get("source_sha256", ""),
        "wall_s": elapsed,
        "passed": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify FormalGen Open Physics Registry mechanisms with Lean 4.12.")
    parser.add_argument("--slug", help="Verify a single mechanism slug under mechanisms/")
    parser.add_argument("--strict", action="store_true", help="Fail if zero mechanisms exist")
    parser.add_argument("--verify-example", action="store_true", help="Also verify examples/sunflower_bamboo")
    args = parser.parse_args()

    mech_root = ROOT / "mechanisms"
    out_root = ROOT / "results" / "registry_verify"
    out_root.mkdir(parents=True, exist_ok=True)

    dirs = sorted(
        d for d in mech_root.iterdir()
        if d.is_dir() and not d.name.startswith((".", "_"))
    ) if mech_root.is_dir() else []

    if args.slug:
        dirs = [d for d in dirs if d.name == args.slug]
        if not dirs:
            print(f"ERROR: mechanism '{args.slug}' not found under mechanisms/", file=sys.stderr)
            return 1

    if args.strict and not dirs:
        print("ERROR: no mechanisms found under mechanisms/", file=sys.stderr)
        return 1

    summaries = []
    failures = []
    total_started = time.perf_counter()

    for d in dirs:
        print(f"[verify] {d.name} ...", flush=True)
        try:
            summary = verify_mechanism(d, out_root)
            summaries.append(summary)
            print(
                f"  PASS {summary['slug']} | objects={summary['objects']} maps={summary['maps']} "
                f"decls={summary['declarations']} axioms={summary['axioms_used']} ({summary['wall_s']}s)",
                flush=True,
            )
        except Exception as exc:
            failures.append({"slug": d.name, "error": str(exc)})
            print(f"  FAIL {d.name}: {exc}", file=sys.stderr, flush=True)

    if args.verify_example:
        from formalgen import library
        print("[verify] examples/sunflower_bamboo ...", flush=True)
        ex_started = time.perf_counter()
        library.verify_case(ROOT / "examples" / "sunflower_bamboo", out_root / "_example_sunflower_bamboo")
        print(f"  PASS examples/sunflower_bamboo ({round(time.perf_counter() - ex_started, 2)}s)", flush=True)

    report = {
        "passed": len(failures) == 0,
        "verified_count": len(summaries),
        "failed_count": len(failures),
        "wall_s": round(time.perf_counter() - total_started, 2),
        "mechanisms": summaries,
        "failures": failures,
    }
    (out_root / "summary.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nRegistry verification complete: {len(summaries)} passed, {len(failures)} failed ({report['wall_s']}s)")
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
