# Upper Bound on Lebesgue's Convex Universal Covering Constant

We prove in Lean 4.36.0 (`Mathlib v4.36.0`) that Lebesgue's convex universal covering constant $C_{13b}$ ([`teorth/optimizationproblems` constant `13b`](https://teorth.github.io/optimizationproblems/constants/13b.html)) satisfies

$$C_{13b} < \frac{16881627}{20000000} = 0.84408135$$

and exhibit an explicit convex universal cover `K : Set ℂ` (a convex outer polygon defined by 373 outward-rounded Q44 half-planes) whose 2D Lebesgue measure is strictly below this bound.

## Prior Upper Bounds (`constants/13b.md`)

Asterisks (`*`) mark unrefereed candidate entries on `constants/13b.md`.

| Upper Bound | Reference | Notes |
| :--- | :--- | :--- |
| $\le 0.844115297128419059\dots$ | `[BBG2015]` | Computer-assisted bound (Baez–Bagdasaryan–Gibbs) |
| $\le 0.8440935944$ | `[Gib2018]` | Certified record (Gibbs) |
| $< 211023203/250000000 = 0.844092812^*$ | `[Du2026-13b]` | Prior v1 Lean 4.36.0 formalization in this repo (`86cb7c255578`, 1,209 half-planes) |
| $< 0.84409176^*$ | `[Iqb2026s]` | Unrefereed candidate (`844091759331 / 10^12`) |
| $< 0.84408618768656634^*$ | `[Gu2026]` | Unrefereed candidate (area in $(0.84408618768656608, 0.84408618768656634)$) |
| $< 0.844085539018^*$ | `[NW2026-13b]` | Unrefereed candidate (parameter refinement of `[Gu2026]`) |
| $< 0.84408315331^*$ | `[NW2026-13bB]` | Unrefereed candidate (parameter refinement of `[Gu2026]`) |
| $< 16881627/20000000 = 0.84408135$ | This work (v2) | Lean 4.36.0 formalization (373 outward-rounded Q44 half-planes; below `[NW2026-13bB]` by $1.80331 \times 10^{-6}$ and `[Gib2018]` by $1.22444 \times 10^{-5}$) |

## Method Overview

1. **Constant-width completion and angle selection**: Every planar set $S \subseteq \mathbb{C}$ of diameter at most $1$ is contained in a convex body $M$ of constant width $1$. Adapting the polygonal odd-count angle-selection lemma of `[Gu2026]` for the $\pi/3$-antiperiodic hexagon-deviation function `hexDev M`, $M$ is placed in the regular hexagon `regHex` of **inradius $1/2$** (width $1$ between opposite parallel sides) with `hexDev M (-δ) * hexDev M δ ≤ 0`, where $\delta = 2\arctan(13/250)$.
2. **Polygonal cover construction**: Using rational parameters $a = 251/2000$, $b_V = -37033/1000000$, and $t = \tan(\delta/2) = 13/250$, the cover $K$ is constructed as a convex outer polygon defined by 373 outward-rounded Q44 (`ONE = 2^44`) half-planes (replacing the continuous curve segment $\Gamma$ of `[Gu2026]` in the geometric construction by a single outer exit triangle, while discretizing the boundary with outward-rounded half-planes). Its Lebesgue area is bounded strictly below $16881627/20000000$ by `exactPoly_volume_lt`.
3. **Excluding simultaneous top exits**: In `[Gu2026]`, the dual vectors $A_0 = L(c_0) - R$ and $H_0 = L(c_0) - M(d_0)$ are fixed, while the dual lower bound retains a projection term depending on the exit point $x$. Here, applying the hexagon support constraint $(-w) \cdot z \le 1/2$ (together with `H0_R = L(a) - M(D(a))`) removes the dependence on $x$ from the affine lower bound, yielding `hexDev M δ ≥ m_0 + gz · (y - V)` for all points $y$ of the reflection of $M$ across the line at angle $\pi/3$ (`S_R` in `ZeroGammaProof.lean`). This rules out simultaneous top exits across the outer exit triangle (vertices `I0_R`, `V_R`, `WA_R`) with Lean-certified `m_0 > 0` (numerically $m_0 \approx 1.006 \times 10^{-6}$, though Lean formally checks only `0 < m0_R`). Lower-left exits across the lower exit triangle (vertices `Ue_R`, `Te_R`, `CLL_R`) are handled by three symmetries of the regular hexagon (two reflections and a rotation by $2\pi/3$).

## Layout and Building

| Entry | Role |
| :--- | :--- |
| [`upper-bound-lean/Challenge.lean`](upper-bound-lean/Challenge.lean) | Target specification `C13b.c13b_lebesgue_universal_cover_ub` |
| [`upper-bound-lean/Solution.lean`](upper-bound-lean/Solution.lean) | Proof entry point (does not import `Challenge.lean`) |
| [`upper-bound-lean/comparator.json`](upper-bound-lean/comparator.json) | Comparator configuration |
| [`upper-bound-lean/README.md`](upper-bound-lean/README.md) | Detailed module overview, verification notes, and references |

```bash
cd upper-bound-lean
lake exe cache get
lake build Challenge Solution
```

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files across the repository outside itself (`25` entries). `upper-bound-lean/SHA256SUMS.txt` covers only files inside `upper-bound-lean/` outside itself (`18` entries).

## AI Assistance

Prepared with AI assistance.

---

## License and Attribution

Licensed under [Apache License 2.0](LICENSE). See [LICENSE](LICENSE), [NOTICE](NOTICE), and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) (which reproduces the MIT License text for the adapted material from `[Gu2026]`).
