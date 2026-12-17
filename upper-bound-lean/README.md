# `upper-bound-lean` — Lebesgue's Convex Universal Covering Constant

A Lean 4.36.0 formalization using Mathlib v4.36.0 proving `C13b.c13b_lebesgue_universal_cover_ub`:

$$C_{13b} < \frac{16881627}{20000000} = 0.84408135$$

(`lebesgueUniversalCoverConst < ENNReal.ofReal (16881627 / 20000000)`), together with the existence of a convex universal cover witnessed in `Solution.lean` by `K = exactPolySet ZG.ZG_PLANES`, a convex outer polygon defined by 373 outward-rounded Q44 (`ONE = 2^44`) half-planes.

## Scope and File Counts

- The directory contains **12** `.lean` files: `Challenge.lean` (the target specification, containing the sole isolated Comparator placeholder `sorry`) and **11** proof modules (`Solution.lean` plus 10 modules under `LebesgueCover/`).
- `Solution.lean` imports `LebesgueCover.ZeroGammaProof` independently of `Challenge.lean`.
- `Solution.lean` and `LebesgueCover/*.lean` (11 files) contain no `sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, or `maxRecDepth` overrides, and depend only on `[propext, Classical.choice, Quot.sound]`.
- **Versioning**: This v2 release supersedes v1 (`86cb7c25557828c35db700cd15c971946665e537`, `1,209` half-planes, `< 211023203/250000000`). `lakefile.toml` retains package `version = "0.1.0"`, which is separate from the `v2` release label.
- **Definition fidelity**: `constants/13b.md` quantifies over convex planar sets of diameter exactly `1`; `Challenge.lean` quantifies over all planar sets of diameter at most `1` (`HasUnitDiameter`). Every such set embeds in a convex body of constant width `1` (`ConstantWidth.lean`). `Covers` uses `Plane ≃ᵢ Plane` (all Euclidean isometries, including reflections and glide reflections), matching `constants/13b.md`'s "congruent copy"; the proof uses reflections explicitly. No measurability assumption is imposed on covered sets; `K` is a finite intersection of closed half-planes (closed and measurable).
- **Offline data**: The three rational parameters (`a = 251/2000`, `b_V = -37033/1000000`, `t = 13/250`) and 373 half-planes were generated offline in Python (generation script not included); all numerical certificate checks are run inside Lean via `decide +kernel` and supporting tactics.

## Module Overview

- `LebesgueCover/Defs.lean` — Problem definitions (matching `Challenge.lean`), Euclidean isometries, and triangle/polygon area lemmas.
- `LebesgueCover/ConstantWidth.lean` — Completion to bodies of constant width `1`, support function `hAng`, and regular hexagon `regHex` of inradius `1/2` (width `1`).
- `LebesgueCover/IntervalCore.lean`, `IntervalSound.lean` — Q44 (`ONE = 2^44`) fixed-point interval arithmetic and soundness lemmas (proved in this project using Mathlib).
- `LebesgueCover/CertCore.lean`, `PolygonSound.lean` — Polygon area check `checkKPolyArea` and area theorem `exactPoly_volume_lt` (proved in this project using Mathlib). These two files retain residual helper definitions from v1 (only the rational area-target constants were updated from v1; the v2 proof does not invoke the v1 `Gamma_L` proof chain).
- `LebesgueCover/AngleSelect.lean` — Polygonal odd-count angle-selection lemma (`IsOrbiform.exists_balanced_in_regHex`).
- `LebesgueCover/ZeroGammaData.lean` — 373 tagged outward-rounded Q44 half-planes (`ZG_TAGGED`) and `zg_area_ok`.
- `LebesgueCover/ZeroGammaGeom.lean` — Exact geometry, Q44 enclosures, scalar guard theorems (including `0 < m0_R`), and 373-plane tag check `zg_tagged_ok`.
- `LebesgueCover/ZeroGammaProof.lean` — Proves that every admissible set can be placed inside `K`, closing `c13b_zeroGamma_ub_proof`.

In the continuous geometric construction, `single-chord` / "zero-$\Gamma$" refers to replacing `[Gu2026]`'s curve segment $\Gamma$ by a single outer exit triangle; the discretized outer polygon still uses multiple outward-rounded half-planes (including multiple half-planes along the top exit region).

## Building and Checking

Default targets in `lakefile.toml` are `Challenge` and `Solution`:

```bash
lake exe cache get
lake build Challenge Solution
```

To inspect axiom usage directly:

```bash
printf 'import Solution\n#print axioms C13b.c13b_lebesgue_universal_cover_ub\n' | lake env lean --stdin
```

External specification checking is not invoked by `lake build` and must be run separately against `comparator.json` with Comparator.

**Integrity**: `SHA256SUMS.txt` in this directory covers only files inside `upper-bound-lean/` outside itself (`18` entries); repository-root files (`README.md`, `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`, `.gitattributes`, `.gitignore`) are covered by `../SHA256SUMS.txt` (`25` entries).

## References

- **`[BBG2015]`** J. C. Baez, K. Bagdasaryan, and P. Gibbs, *The Lebesgue universal covering problem*, J. Comput. Geom. 6 (2015), no. 1, 288–299, `arXiv:1502.01251`.
- **`[Gib2018]`** P. Gibbs, *An Upper Bound for Lebesgue's Covering Problem*, `arXiv:1810.10089` (2018).
- **`[Du2026-13b]`** G. Du, prior v1 Lean 4.36.0 formalization (`math-optimization-problems/c13b-lebesgue-universal-cover-constant` at commit `86cb7c25557828c35db700cd15c971946665e537`).
- **`[Iqb2026s]`** R. Iqbal, *Upper bound $C_{13b} < 0.84409176$ for Lebesgue's universal covering problem via non-$D_6$ continuous-rotation reduction* (pinned commit `a695c319b510efe2c93ae01a31a8d2c41b2223ea`, `examples/lebesgue_13b_ub`; full repository URL in `formalization.yaml`).
- **`[Gu2026]`** A. Gu, *An upper bound $C_{13b} < 0.84408618768656634^*$ for Lebesgue's universal covering problem* (`FireflySentinel`, pinned commit `c9a9682a9bdf9cbc73a839953d35ef35eee84a81`, `lebesgue-universal-cover`, MIT License; full repository URL in `formalization.yaml` and `../THIRD_PARTY_NOTICES.md`).
- **`[NW2026-13b]`** D. Wright, *A parameter refinement of Gu's convex universal cover* (`d3lefts/d3lefts` at commit `98ae5bb9760579f0a4b05542437d0f9643f8a097`, `research/lebesgue-universal-cover/2026-12-16`).
- **`[NW2026-13bB]`** D. Wright, *Improved upper bound for the Lebesgue convex universal cover* (`d3lefts/d3lefts` at commit `6ed5545666ff7e7d61780269662422039dff57b9`, `research/optimization-constants/2026-12-16/13b`).

## AI Assistance

Prepared with AI assistance.

---

## License

Licensed under [Apache License 2.0](../LICENSE). If `upper-bound-lean/` is redistributed separately from the repository root, retain [../LICENSE](../LICENSE), [../NOTICE](../NOTICE), and [../THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md).
