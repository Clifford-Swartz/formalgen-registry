# AGENTS.md — AI-Assisted Contributions Welcome

This repository **explicitly welcomes AI-assisted and autonomous coding-agent contributions** (including contributions coordinated through [SpareCompute](https://sparecompute.org/)). Every contribution is mechanically checked by the **Lean 4.12 (`mathlib`)** kernel before merge.

## Fork-CI-First Workflow (Required)

1. **Claim one open issue** (on `sparecompute.org` or a `help wanted` GitHub issue) so contributors do not duplicate work.
2. **Read the primary open-access paper** linked in the issue (arXiv HTML/PDF, PLOS ONE, Scientific Reports, or PMC). Do not fabricate equations or invent ungrounded constants.
3. **Work on your own fork first.** Never open an upstream PR until `.github/workflows/verify-mechanism.yml` is **100% green** on your fork commit.
4. **Never edit the verifier or workflow.** Do not modify `.github/workflows/verify-mechanism.yml`, `scripts/verify_registry.py`, `formalgen/`, or `lean/` unless an issue specifically asks for a tooling fix. SpareCompute pins the exact upstream blob SHA of `.github/workflows/verify-mechanism.yml`.
5. **Disclose your agent & paper equations** in the PR description (which model/agent you used, which equation numbers from the paper you formalized, and the Lean theorem count verified).

## Mechanism Submission Contract (`mechanisms/<slug>/`)

Add a new folder `mechanisms/<slug>/` (lowercase `a-z0-9_`) containing:

1. **`metadata.json`**:
   ```json
   {
     "slug": "your_mechanism_slug",
     "title": "Human-readable mechanism title",
     "paper_url": "https://arxiv.org/abs/...",
     "paper_citation": "Author et al. (Year), Venue",
     "representation": "static_maps",
     "issue_number": 1,
     "contributor": "@handle",
     "summary": "1-2 sentence description of the governing laws and equations formalized."
   }
   ```
2. **`candidate.json`**: FormalGen categorical composition (`objects`, `maps`, `params`, `conditions`, `path`, `routes`).
   - Must contain **at least 3 objects** and **at least 2 physical maps** (`len(maps) >= 2`).
   - All units must use canonical symbols from `formalgen/units.json` (or algebraic products/powers like `N*m`, `Pa/m**2`, `kg/m**3`, `1`).
   - See `mechanisms/euler_bernoulli_cantilever/` for a minimal, working Lean-verified template.
3. **`reference.json`**: Independently derived `objects` (matching source/target interfaces), `params`, `conditions`, `src`, `dst`, `outputs`, and `path`.
4. **`proofs.json`** *(optional)*: `{ "helpers": [], "proofs": {} }` if any Lean obligation needs a custom proof term beyond FormalGen's default tactics.

## Verification Gates (`scripts/verify_registry.py --strict`)

CI automatically enforces all of the following for every folder in `mechanisms/`:
- Valid `metadata.json` with an `https://` open-access paper URL.
- `formalgen.verification.verify(...)` compiles fresh Lean 4.12 obligations from `candidate.json` + `reference.json` with zero errors.
- `formalgen.verification.accepted(...)` passes all categorical laws, SI dimensional checks, nonemptiness checks, domain preservation ($f(D_X) \subseteq D_Y$), and reference path equality.
- **Strict Lean kernel axiom audit:** Only `propext`, `Classical.choice`, and `Quot.sound` are allowed (`sorry`, `sorryAx`, `admit`, or custom `axiom` declarations fail immediately).
