# `upper-bound-lean` — `C_13b < 16881627 / 20000000`

Self-contained Lean 4.36.0 + Mathlib v4.36.0 package proving
`C13b.c13b_lebesgue_universal_cover_ub`:

`lebesgueUniversalCoverConst < ENNReal.ofReal (16881627 / 20000000)`

(`16881627 / 20000000 = 0.84408135` exact) and exhibiting an explicit 373-half-plane convex
universal cover `K = exactPolySet ZG.ZG_PLANES` of area strictly below `16881627 / 20000000`.

## Build

```bash
lake exe cache get
lake build Challenge Solution
```

`Challenge.lean` holds the standalone Palomar specification (ending in `sorry`).
`Solution.lean` imports `LebesgueCover.ZeroGammaProof` (never `Challenge`) and closes
`C13b.c13b_lebesgue_universal_cover_ub` under standard axioms only
(`[propext, Classical.choice, Quot.sound]`). All 12 `.lean` files use the Lean 4.36.0
`module` header, with zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
`maxHeartbeats`, or `maxRecDepth` overrides in `Solution.lean` and `LebesgueCover/*.lean`.

## Module Overview

- `LebesgueCover/Defs.lean` — `Plane := ℂ`, `HasUnitDiameter`, `Covers`, `IsConvexUniversalCover`, `lebesgueUniversalCoverConst` (identical to `Challenge.lean`), `rotIso`, `reflIso`, `transIso`, triangle area.
- `LebesgueCover/ConstantWidth.lean` — Zorn completion to constant-width orbiforms, support function `hAng`, regular hexagon `regHex`.
- `LebesgueCover/IntervalCore.lean`, `IntervalSound.lean` — Q44 (`ONE = 2^44`) fixed-point interval arithmetic and soundness.
- `LebesgueCover/CertCore.lean`, `PolygonSound.lean` — `ExactPlane`, `checkExactArcPlane`, `checkExactHalfPlane`, `checkKPolyArea`, and `exactPoly_volume_lt` (`< 16881627 / 20000000`).
- `LebesgueCover/AngleSelect.lean` — polygonal odd-count angle-selection lemma (`IsOrbiform.exists_balanced_in_regHex`).
- `LebesgueCover/ZeroGammaData.lean` — 373 tagged Q44 outer tangent planes (`ZG_TAGGED`) and `zg_area_ok` (`by decide +kernel`).
- `LebesgueCover/ZeroGammaGeom.lean` — exact geometry (`a = 251/2000`, `b_V = -37033/1000000`, `t = 13/250`), Q44 enclosures, scalar guard theorems, and 373-plane tag check `zg_tagged_ok` (`by decide +kernel`).
- `LebesgueCover/ZeroGammaProof.lean` — single-point dual (`A_0 = -w`), exit triangles `Δ(U_e, T_e, C_LL)` and `Δ(I_0, V, W_A)`, lower-left three-symmetry placement, and `c13b_zeroGamma_ub_proof`.
