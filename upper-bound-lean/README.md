# LebesgueCoverC13b: Unconditional Upper Bound `C_{13b} < 211023203 / 250000000`

This directory contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `C13b.c13b_lebesgue_universal_cover_ub`: Lebesgue's convex universal covering constant satisfies

$$C_{13b} < \frac{211023203}{250000000} = 0.8440928120,$$

together with the explicit existence of a convex universal cover $K \subseteq \mathbb{C}$ whose 2D Lebesgue measure is strictly below $211023203 / 250000000$, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Result

A planar set $K \subseteq \mathbb{C}$ is a *universal cover* if every subset $S \subseteq \mathbb{C}$ of Euclidean diameter at most $1$ admits a Euclidean isometry $g : \mathbb{C} \simeq_i \mathbb{C}$ (including translations, rotations, and reflections) with $g(S) \subseteq K$. Constant `13b` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/13b.html) is the infimal 2D Lebesgue area over all convex universal covers. Working at Gibbs's slant angle $\sigma = 1.5494^\circ$, the proved bound $C_{13b} < 211023203 / 250000000 = 0.8440928120$ strictly improves Philip Gibbs's (2018) upper bound $0.8440935944$ by shaving an additional convex region along the implicit double-entry boundary curve $\Gamma_L$ and outer boundary $\Gamma^*$ (encoded as the 1,209-half-plane convex polygon `K_poly`), rather than only recomputing Gibbs's original cover.

## Proof Architecture

The main theorem in `Solution.lean` imports `LebesgueCover.MainProof` (and never imports `Challenge`) and combines six self-contained components over Mathlib:

1. **Planar Geometry & Exact Polygon Area (`LebesgueCover.Defs`, `LebesgueCover.PolygonSound`)**:
   - Defines `HasUnitDiameter`, `Covers`, `IsConvexUniversalCover`, and `lebesgueUniversalCoverConst` identically to `Challenge.lean`, and proves the star-triangulation Lebesgue measure upper bound `exactPoly_volume_lt` for exact rational-normal convex polygons.
2. **Orbiform Completion & Pal's Hexagon (`LebesgueCover.ConstantWidth`)**:
   - Proves that every unit-diameter planar set is contained in a constant-width-$1$ convex body (orbiform), and that every orbiform can be placed inside the slanted Pal hexagon `slantedPal σ_rad` at angle $\sigma = 7747 / 5000^\circ = 1.5494^\circ$.
3. **Q44 Fixed-Point Interval Arithmetic & Gibbs ODE Coordinates (`LebesgueCover.IntervalCore`, `LebesgueCover.IntervalSound`, `LebesgueCover.CertCore`, `LebesgueCover.GibbsBase`, `LebesgueCover.GibbsODE`)**:
   - Implements Q44 (`ONE = 2^44 = 17592186044416`) fixed-point interval arithmetic, circle-circle intersection and mean-value Jacobian bounds, certifies `X_real s t` monotonicity and antipodal overlap on $[-\theta, \theta] \times [-\tau, \tau]$, and proves soundness of the Stage 3 quadtree loop and feasible-pair table.
4. **Slanted-Hexagon Propositions 9* & 10* and Stage 4 Continuous-Rotation IVT (`LebesgueCover.Stage4Sound`, `LebesgueCover.GibbsCover`)**:
   - Proves the slanted-hexagon variants (marked with `*` to distinguish them from Gibbs's original Propositions 9 and 10) `prop10_avoid_EH` (every orbiform in `slantedPal σ_rad` has a congruent copy — via the identity or a reflection — inside `slantedPal σ_rad` that avoids corner $E_H$) and `prop9_enter_AHstar` (if an orbiform enters corner $A_H^*$, reflecting it across the $60^\circ$ symmetry axis places a congruent copy inside `slantedPal σ_rad \ E_H`).
   - Resolves simultaneous double entry via the 17-box Stage 3 quadtree cover (`Shards.Stage3_01`–`Stage3_04`), 2,016 verified angle-table entries (`Shards.Ang01`–`Ang04`), and 63 strip-pair Stage 4 continuous-rotation IVT + $D_6$ LP-dual certificates (`Shards.Stage4_01`–`Stage4_12`), yielding an isometry strictly separated from all 38 chords of `GAMMA_STAR_CHORDS`.
5. **Stage 5 $\Gamma_L$ / $\Gamma^*$ Separation & `K_poly` Coverage (`LebesgueCover.Stage5Sound`, `LebesgueCover.Shards.Stage5_01`–`Stage5_04`)**:
   - Certifies the implicit boundary curve $q_L(\lambda)$ on $\lambda \in [0, 1]$ with $n^* = (-12201/32201, 29800/32201)$, $c^* = 104381/200000$, intersection root $\lambda_{Q_L} \in [216582/1000000, 216591/1000000]$, 20-panel $\Gamma^*$ chord separation (`checkGammaStarChords_sound`), 320-panel $\Gamma_L$ upper-envelope certification (`evalGammaLPanel_sound`), and all 1,209 exact tagged half-planes of `K_POLY_TAGGED` (`checkKPolyTaggedPlane_sound`).
6. **Master Assembly & Axiom Audit (`LebesgueCover.MainProof`, `Solution.lean`, `AxiomAudit.lean`)**:
   - Assembles the verified sharded certificates via `universal_cover_K_poly` to prove `C13b.c13b_lebesgue_universal_cover_ub` and verifies `#print axioms`.

## Scope & Limitations

- The Lean proof certifies `lebesgueUniversalCoverConst < ENNReal.ofReal (211023203 / 250000000)` and the existence of an explicit convex universal cover `K` with `volume K < ENNReal.ofReal (211023203 / 250000000)` unconditionally under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The upper bound $C_{13b} < 0.8440928120$ does not determine the exact value of Lebesgue's convex universal covering constant.
- The formalization is machine-checked in Lean 4.36.0 under standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [Apache-2.0](../LICENSE) (Apache License, Version 2.0). See [NOTICE](NOTICE) for third-party attributions (`LebesgueCover/Defs.lean` adapts triangle-area code from Ethan Keller's Apache-2.0 `moser-worm-improved-bounds`).
