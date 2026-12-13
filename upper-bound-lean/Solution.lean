module

public import LebesgueCover.MainProof

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b

theorem c13b_lebesgue_universal_cover_ub :
    lebesgueUniversalCoverConst < ENNReal.ofReal (211023203 / 250000000 : ℝ) ∧
    ∃ K : Set Plane, IsConvexUniversalCover K ∧
      volume K < ENNReal.ofReal (211023203 / 250000000 : ℝ) :=
  c13b_lebesgue_universal_cover_ub_proof

end C13b
