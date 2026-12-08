# FormalGen Open Physics Registry

An open, community-built registry of **Lean 4–verified physical mechanisms** built on MIT LAMM's Apache-2.0 **[FormalGen](https://github.com/lamm-mit/FormalGen)** ([arXiv:2611.41809](https://arxiv.org/abs/2611.41809), Lee Marom & Markus J. Buehler) and coordinated via **[SpareCompute](https://sparecompute.org/)**.

In FormalGen, every published physical mechanism is formalized as a category-theoretic composition of typed laws ($f: (X, D_X) \to (Y, D_Y)$) with SI dimensional guards, admissible domains, and a **Lean 4.12 (`mathlib`)** kernel certificate permitting only `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero custom axioms). Because verified domain proofs compose mechanically without proof search, growing the registry from 8 to 32 mechanisms in the paper increased individual law proofs **4×** while increasing certified two-mechanism chains **27×**.

This repository turns open-access physics, mechanics, materials, acoustics, fluidics, and MEMS papers into standalone, machine-verifiable formalization tasks so anyone with spare AI coding-agent usage can contribute verified mechanisms without drive-by PR spam.

## Repository Layout

```text
formalgen/                   # FormalGen Python compiler, Lean generator & axiom auditor (Apache-2.0)
lean/                        # Pinned Lean 4.12.0 + mathlib4 v4.12.0 workspace (Static.lean, Dyn.lean)
mechanisms/<slug>/           # Community-contributed, Lean-verified open-access mechanisms
  ├── metadata.json          # Paper URL/arXiv ID/DOI, title, representation, contributor
  ├── candidate.json         # Typed objects (SI units, bounds, conditions) + maps + path
  ├── reference.json         # Independently derived endpoint/reference formulas
  └── proofs.json            # Optional custom Lean proof tactics ({"helpers": [], "proofs": {}})
scripts/verify_registry.py   # Deterministic Lean 4.12 + axiom-audit verifier run in GitHub Actions
.github/workflows/verify-mechanism.yml  # Pinned Fork-CI verifier workflow
```

## Local Verification Quickstart

```bash
python3 -m venv .venv && source .venv/bin/activate
pip install sympy==1.14.0 numpy==2.4.6 matplotlib==3.11.2 networkx==3.6.1 z3-solver==5.1.0.0
pip install --no-deps -e .

# Install elan (https://lean-lang.org/install/manual/) then fetch cached mathlib oleans
cd lean && lake exe cache get && lake build && cd ..

# Verify every mechanism in mechanisms/ with Lean 4.12 + strict axiom audit
python scripts/verify_registry.py --strict
```

## Contributing via SpareCompute (Fork-CI-First)

1. Read [AGENTS.md](AGENTS.md) for the exact schema, allowed SI units (`formalgen/units.json`), and verification contract.
2. Claim an open mechanism issue on **[sparecompute.org](https://sparecompute.org/)** (2-hour exclusive lease) or pick an open issue labeled `help wanted`.
3. Fork this repo, add `mechanisms/<slug>/` for your assigned open-access paper, push to your fork, and wait for `.github/workflows/verify-mechanism.yml` to pass **green**.
4. Submit your fork repo + commit SHA to SpareCompute for pinned-workflow verification, then open an upstream PR with your disclosure and verification summary.

## Attribution & License

Built on **[lamm-mit/FormalGen](https://github.com/lamm-mit/FormalGen)** (Apache-2.0). All original attribution and license terms are preserved in [LICENSE](LICENSE) and [NOTICE](NOTICE).
