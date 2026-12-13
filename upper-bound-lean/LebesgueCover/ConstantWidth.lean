module

public import LebesgueCover.Defs
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


@[expose] public section

open Set Metric Filter Topology Complex Real

namespace C13b


def IsOrbiform (M : Set Plane) : Prop :=
  M.Nonempty ∧ HasUnitDiameter M ∧ ∀ z : Plane, (∀ x ∈ M, dist z x ≤ 1) → z ∈ M

theorem exists_orbiform_superset {S : Set Plane} (hS : HasUnitDiameter S) :
    ∃ M : Set Plane, S ⊆ M ∧ IsOrbiform M := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  ·
    have hS0 : HasUnitDiameter ({0} : Set Plane) := by
      intro x hx y hy; simp only [mem_singleton_iff] at hx hy; subst hx; subst hy; simp
    let ℱ : Set (Set Plane) := {T | ({0} : Set Plane) ⊆ T ∧ HasUnitDiameter T}
    have hmem0 : ({0} : Set Plane) ∈ ℱ := ⟨subset_rfl, hS0⟩
    have hchain : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ ℱ, ∀ T ∈ C, T ⊆ ub := by
      intro C hC hch ⟨T₀, hT₀⟩
      refine ⟨⋃₀ C, ⟨(hC hT₀).1.trans (subset_sUnion_of_mem hT₀), ?_⟩, fun T hT => subset_sUnion_of_mem hT⟩
      rintro x ⟨T₁, hT₁, hx⟩ y ⟨T₂, hT₂, hy⟩
      rcases hch.total hT₁ hT₂ with h12 | h21
      · exact (hC hT₂).2 x (h12 hx) y hy
      · exact (hC hT₁).2 x hx y (h21 hy)
    obtain ⟨M, _, hM_max⟩ := zorn_subset_nonempty ℱ hchain {0} hmem0
    have hM_mem : M ∈ ℱ := hM_max.prop
    refine ⟨M, empty_subset M, ⟨0, hM_mem.1 (mem_singleton 0)⟩, hM_mem.2, ?_⟩
    intro z hz
    have hMz : M ∪ {z} ∈ ℱ := by
      refine ⟨hM_mem.1.trans subset_union_left, ?_⟩
      intro x hx y hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact hM_mem.2 x hx y hy
      · rw [dist_comm]; exact hz x hx
      · exact hz y hy
      · simp
    have hsub := hM_max.eq_of_subset hMz subset_union_left
    rw [hsub]; exact Or.inr (mem_singleton z)
  · let ℱ : Set (Set Plane) := {T | S ⊆ T ∧ HasUnitDiameter T}
    have hmemS : S ∈ ℱ := ⟨subset_rfl, hS⟩
    have hchain : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ ℱ, ∀ T ∈ C, T ⊆ ub := by
      intro C hC hch ⟨T₀, hT₀⟩
      refine ⟨⋃₀ C, ⟨(hC hT₀).1.trans (subset_sUnion_of_mem hT₀), ?_⟩, fun T hT => subset_sUnion_of_mem hT⟩
      rintro x ⟨T₁, hT₁, hx⟩ y ⟨T₂, hT₂, hy⟩
      rcases hch.total hT₁ hT₂ with h12 | h21
      · exact (hC hT₂).2 x (h12 hx) y hy
      · exact (hC hT₁).2 x hx y (h21 hy)
    obtain ⟨M, _, hM_max⟩ := zorn_subset_nonempty ℱ hchain S hmemS
    have hM_mem : M ∈ ℱ := hM_max.prop
    obtain ⟨x₀, hx₀⟩ := hSne
    refine ⟨M, hM_mem.1, ⟨x₀, hM_mem.1 hx₀⟩, hM_mem.2, ?_⟩
    intro z hz
    have hMz : M ∪ {z} ∈ ℱ := by
      refine ⟨hM_mem.1.trans subset_union_left, ?_⟩
      intro x hx y hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact hM_mem.2 x hx y hy
      · rw [dist_comm]; exact hz x hx
      · exact hz y hy
      · simp
    have hsub := hM_max.eq_of_subset hMz subset_union_left
    rw [hsub]; exact Or.inr (mem_singleton z)

lemma IsOrbiform.eq_iInter_closedBall {M : Set Plane} (hM : IsOrbiform M) :
    M = ⋂ x ∈ M, closedBall x 1 := by
  ext z
  simp only [mem_iInter, mem_closedBall]
  exact ⟨fun hz x hx => hM.2.1 z hz x hx, fun hz => hM.2.2 z hz⟩

lemma IsOrbiform.isClosed {M : Set Plane} (hM : IsOrbiform M) : IsClosed M := by
  rw [hM.eq_iInter_closedBall]
  exact isClosed_biInter fun _ _ => isClosed_closedBall

lemma IsOrbiform.isBounded {M : Set Plane} (hM : IsOrbiform M) : Bornology.IsBounded M := by
  obtain ⟨x₀, hx₀⟩ := hM.1
  exact isBounded_closedBall.subset fun z hz => mem_closedBall.mpr (hM.2.1 z hz x₀ hx₀)

lemma IsOrbiform.isCompact {M : Set Plane} (hM : IsOrbiform M) : IsCompact M :=
  Metric.isCompact_of_isClosed_isBounded hM.isClosed hM.isBounded

lemma IsOrbiform.convex {M : Set Plane} (hM : IsOrbiform M) : Convex ℝ M := by
  rw [hM.eq_iInter_closedBall]
  exact convex_iInter fun x => convex_iInter fun _ => convex_closedBall x 1

lemma IsOrbiform.image_isometry {M : Set Plane} (hM : IsOrbiform M) (g : Plane ≃ᵢ Plane) :
    IsOrbiform (g '' M) := by
  refine ⟨hM.1.image g, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [g.dist_eq]; exact hM.2.1 x hx y hy
  · intro z hz
    have hpre : g.symm z ∈ M := hM.2.2 (g.symm z) fun x hx => by
      have := hz (g x) ⟨x, hx, rfl⟩
      rw [← g.dist_eq, g.apply_symm_apply]; exact this
    exact ⟨g.symm z, hpre, g.apply_symm_apply z⟩


noncomputable def supportFn (M : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun p => dot2 u p) '' M)

noncomputable def hAng (M : Set Plane) (θ : ℝ) : ℝ :=
  supportFn M (unitVec θ)

lemma continuous_dot2_right (u : Plane) : Continuous (fun p : Plane => dot2 u p) := by
  unfold dot2
  fun_prop

lemma IsOrbiform.exists_support_point {M : Set Plane} (hM : IsOrbiform M) (u : Plane) :
    ∃ p ∈ M, dot2 u p = supportFn M u ∧ ∀ x ∈ M, dot2 u x ≤ dot2 u p := by
  obtain ⟨p, hp, hmax⟩ := hM.isCompact.exists_isMaxOn hM.1 (continuous_dot2_right u).continuousOn
  have hbdd : BddAbove ((fun x => dot2 u x) '' M) :=
    ⟨dot2 u p, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  have heq : supportFn M u = dot2 u p := by
    apply le_antisymm
    · exact csSup_le (hM.1.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)
    · exact le_csSup hbdd ⟨p, hp, rfl⟩
  exact ⟨p, hp, heq.symm, fun x hx => hmax hx⟩

lemma IsOrbiform.dot2_le_supportFn {M : Set Plane} (hM : IsOrbiform M) (u : Plane) {p : Plane}
    (hp : p ∈ M) : dot2 u p ≤ supportFn M u := by
  obtain ⟨q, _, hq, hmax⟩ := hM.exists_support_point u
  rw [← hq]; exact hmax p hp

lemma IsOrbiform.supportFn_le_iff {M : Set Plane} (hM : IsOrbiform M) (u : Plane) (c : ℝ) :
    supportFn M u ≤ c ↔ ∀ p ∈ M, dot2 u p ≤ c := by
  constructor
  · intro h p hp; exact (hM.dot2_le_supportFn u hp).trans h
  · intro h; obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point u; rw [← hpeq]; exact h p hp

theorem IsOrbiform.sub_unit_mem_of_support {M : Set Plane} (hM : IsOrbiform M)
    {u p : Plane} (hu : ‖u‖ = 1) (hp : p ∈ M) (hmax : ∀ x ∈ M, dot2 u x ≤ dot2 u p) :
    p - u ∈ M := by
  set v : Plane := Complex.I * u
  have hv : ‖v‖ = 1 := by simp [v, hu]
  have huv : dot2 u v = 0 := by
    simp only [dot2_apply, v, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hbasis : ∀ w : Plane, w = (dot2 u w) • u + (dot2 v w) • v := by
    intro w
    have hu2 : u.re * u.re + u.im * u.im = 1 := by
      have h := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply, hu] at h; linarith
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, dot2_apply, v, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, smul_eq_mul]
      linear_combination -w.re * hu2
    · simp only [Complex.add_im, Complex.smul_im, dot2_apply, v, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, smul_eq_mul]
      linear_combination -w.im * hu2
  have hpyth : ∀ w : Plane, (dot2 u w) ^ 2 + (dot2 v w) ^ 2 = ‖w‖ ^ 2 := by
    intro w
    have hu2 : u.re * u.re + u.im * u.im = 1 := by
      have h := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply, hu] at h; linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [dot2_apply, v, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith
  by_contra hnot
  set Kp : Set Plane := M ∩ Metric.sphere p 1
  have hKp_compact : IsCompact Kp := hM.isCompact.inter_right isClosed_sphere
  have hKp_vne : ∀ y ∈ Kp, dot2 v (y - p) ≠ 0 := by
    intro y ⟨hyM, hyS⟩ hv0
    have hnorm1 : ‖y - p‖ = 1 := by simpa [Metric.mem_sphere, Complex.dist_eq] using hyS
    have hup : 0 ≤ dot2 u (p - y) := by rw [dot2_sub_right]; linarith [hmax y hyM]
    have hpy := hpyth (y - p)
    rw [hv0, hnorm1] at hpy
    have hdu : dot2 u (y - p) = -1 := by
      have : dot2 u (y - p) = -dot2 u (p - y) := by rw [← dot2_neg_right, neg_sub]
      nlinarith
    have hy_eq : y - p = -u := by
      have hb := hbasis (y - p)
      rw [hdu, hv0, zero_smul, add_zero, neg_one_smul] at hb
      exact hb
    have : y = p - u := by linear_combination hy_eq
    exact hnot (this ▸ hyM)
  have hno_onesided : ∀ sgn : ℝ, sgn ^ 2 = 1 → (∀ y ∈ Kp, 0 < sgn * dot2 v (y - p)) → False := by
    intro sgn hsgn hpos
    have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Kp, δ ≤ sgn * dot2 v (y - p) := by
      rcases Kp.eq_empty_or_nonempty with hKp_e | hKp_ne
      · exact ⟨1, one_pos, fun y hy => False.elim (by rw [hKp_e] at hy; exact hy)⟩
      · have hcont : Continuous (fun y : Plane => sgn * dot2 v (y - p)) := by
          unfold dot2; fun_prop
        obtain ⟨y₀, hy₀, hmin⟩ := hKp_compact.exists_isMinOn hKp_ne hcont.continuousOn
        exact ⟨sgn * dot2 v (y₀ - p), hpos y₀ hy₀, fun y hy => hmin hy⟩
    obtain ⟨δ, hδ0, hδ_le⟩ := hδ
    set w : Plane := (δ / 2) • u + sgn • v
    have hdot_uw : dot2 u w = δ / 2 := by
      simp only [w, dot2_add_right, dot2_smul_right, dot2_self, hu, huv]; ring
    have hdot_neg : ∀ y ∈ Kp, dot2 w (p - y) ≤ -(δ / 2) := by
      intro y hy
      have hyS : ‖p - y‖ = 1 := by
        have := hy.2; rw [Metric.mem_sphere, dist_comm, Complex.dist_eq] at this; exact this
      have h1 : dot2 u (p - y) ≤ 1 := by simpa [hyS] using dot2_le_norm_of_unit hu (p - y)
      have h2 : δ ≤ sgn * dot2 v (y - p) := hδ_le y hy
      have h3 : dot2 v (p - y) = -dot2 v (y - p) := by rw [← dot2_neg_right, neg_sub]
      simp only [w, dot2_add_left, dot2_smul_left, h3]
      nlinarith
    have hex_y : ∀ n : ℕ, ∃ y ∈ M, 1 < ‖(p + ((1 / (n + 1 : ℝ)) • w)) - y‖ := by
      intro n
      set t : ℝ := 1 / (n + 1 : ℝ)
      have ht0 : 0 < t := by positivity
      have hnotin : p + t • w ∉ M := by
        intro hmem
        have hle := hmax (p + t • w) hmem
        rw [dot2_add_right, dot2_smul_right, hdot_uw] at hle
        nlinarith
      by_contra hall; push Not at hall
      exact hnotin (hM.2.2 (p + t • w) fun x hx => by rw [Complex.dist_eq]; exact hall x hx)
    choose yn hynM hyn_gt using hex_y
    obtain ⟨y, hyM, φ, hφ_mono, hy_tend⟩ := hM.isCompact.tendsto_subseq hynM
    have ht_tend : Tendsto (fun n => (1 / (φ n + 1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hnorm_tend : Tendsto (fun n => ‖(p + ((1 / (φ n + 1 : ℝ)) • w)) - yn (φ n)‖) atTop (𝓝 ‖p - y‖) := by
      have h1 : Tendsto (fun n => (p + ((1 / (φ n + 1 : ℝ)) • w)) - yn (φ n)) atTop (𝓝 (p - y)) := by
        simpa using (tendsto_const_nhds.add (ht_tend.smul tendsto_const_nhds)).sub hy_tend
      exact h1.norm
    have hpy_ge : 1 ≤ ‖p - y‖ := ge_of_tendsto hnorm_tend (Eventually.of_forall fun n => (hyn_gt (φ n)).le)
    have hpy_le : ‖p - y‖ ≤ 1 := by simpa [Complex.dist_eq] using hM.2.1 p hp y hyM
    have hyKp : y ∈ Kp := ⟨hyM, by rw [Metric.mem_sphere, dist_comm, Complex.dist_eq]; linarith⟩
    have hdot_ge0 : ∀ n, 0 ≤ 2 * dot2 w (p - yn (φ n)) + (1 / (φ n + 1 : ℝ)) * ‖w‖ ^ 2 := by
      intro n
      set t : ℝ := 1 / (φ n + 1 : ℝ)
      have ht0 : 0 < t := by positivity
      have hgt1 : 1 < ‖(p - yn (φ n)) + t • w‖ := by
        have heq : (p + t • w) - yn (φ n) = (p - yn (φ n)) + t • w := by ring
        rw [← heq]; exact hyn_gt (φ n)
      have hsq : 1 < ‖(p - yn (φ n)) + t • w‖ ^ 2 := by nlinarith
      rw [norm_add_sq_dot2, norm_smul, Real.norm_of_nonneg ht0.le, dot2_smul_right, dot2_comm] at hsq
      have hle1 : ‖p - yn (φ n)‖ ^ 2 ≤ 1 := by
        have h1 : ‖p - yn (φ n)‖ ≤ 1 := by simpa [Complex.dist_eq] using hM.2.1 p hp (yn (φ n)) (hynM (φ n))
        nlinarith [norm_nonneg (p - yn (φ n))]
      have hmul : 0 < t * (2 * dot2 w (p - yn (φ n)) + t * ‖w‖ ^ 2) := by nlinarith
      exact (pos_iff_pos_of_mul_pos hmul).mp ht0 |>.le
    have hlim_ge0 : 0 ≤ 2 * dot2 w (p - y) := by
      have h_tend : Tendsto (fun n => 2 * dot2 w (p - yn (φ n)) + (1 / (φ n + 1 : ℝ)) * ‖w‖ ^ 2)
          atTop (𝓝 (2 * dot2 w (p - y) + 0 * ‖w‖ ^ 2)) :=
        ((continuous_dot2_right w).continuousAt.tendsto.comp (tendsto_const_nhds.sub hy_tend)
          |>.const_mul 2).add (ht_tend.mul tendsto_const_nhds)
      simpa using ge_of_tendsto h_tend (Eventually.of_forall hdot_ge0)
    linarith [hdot_neg y hyKp]
  have hexR : ∃ yR ∈ Kp, 0 < dot2 v (yR - p) := by
    by_contra hall; push Not at hall
    exact hno_onesided (-1) (by norm_num) fun y hy => by
      have hlt := lt_of_le_of_ne (hall y hy) (hKp_vne y hy)
      linarith
  have hexL : ∃ yL ∈ Kp, dot2 v (yL - p) < 0 := by
    by_contra hall; push Not at hall
    exact hno_onesided 1 (by norm_num) fun y hy => by
      have hgt := lt_of_le_of_ne (hall y hy) (hKp_vne y hy).symm
      linarith
  obtain ⟨yR, hyR, hvR⟩ := hexR
  obtain ⟨yL, hyL, hvL⟩ := hexL
  set wR : Plane := yR - p
  set wL : Plane := yL - p
  have hwR1 : ‖wR‖ = 1 := by simpa [wR, Metric.mem_sphere, Complex.dist_eq] using hyR.2
  have hwL1 : ‖wL‖ = 1 := by simpa [wL, Metric.mem_sphere, Complex.dist_eq] using hyL.2
  set xR : ℝ := -dot2 u wR
  set xL : ℝ := -dot2 u wL
  set yR' : ℝ := dot2 v wR
  set yL' : ℝ := -dot2 v wL
  have hxR0 : 0 ≤ xR := by dsimp only [xR, wR]; rw [dot2_sub_right]; linarith [hmax yR hyR.1]
  have hxL0 : 0 ≤ xL := by dsimp only [xL, wL]; rw [dot2_sub_right]; linarith [hmax yL hyL.1]
  have hyR'0 : 0 < yR' := hvR
  have hyL'0 : 0 < yL' := by dsimp only [yL', wL]; linarith
  set D : ℝ := xR * yL' + xL * yR'
  have hD_pos : 0 < D := by
    have hnn : 0 ≤ D := add_nonneg (mul_nonneg hxR0 hyL'0.le) (mul_nonneg hxL0 hyR'0.le)
    rcases eq_or_lt_of_le hnn with hD0 | hDgt
    ·
      have hxR_eq : xR = 0 := by nlinarith
      have hxL_eq : xL = 0 := by nlinarith
      have hyR'_eq : yR' = 1 := by
        have h := hpyth wR; rw [hwR1] at h; dsimp only [xR, yR'] at hxR_eq ⊢; nlinarith
      have hyL'_eq : yL' = 1 := by
        have h := hpyth wL; rw [hwL1] at h; dsimp only [xL, yL'] at hxL_eq ⊢; nlinarith
      have hwR_eq : wR = v := by
        have hb := hbasis wR
        have hu0 : dot2 u wR = 0 := by linarith
        have hv1 : dot2 v wR = 1 := hyR'_eq
        rw [hu0, hv1, zero_smul, zero_add, one_smul] at hb; exact hb
      have hwL_eq : wL = -v := by
        have hb := hbasis wL
        have hu0 : dot2 u wL = 0 := by linarith
        have hv1 : dot2 v wL = -1 := by linarith
        rw [hu0, hv1, zero_smul, zero_add, neg_one_smul] at hb; exact hb
      have hdist : ‖yR - yL‖ = 2 := by
        have heq : yR - yL = (2 : ℝ) • v := by
          have : yR - yL = wR - wL := by dsimp only [wR, wL]; ring
          rw [this, hwR_eq, hwL_eq, sub_neg_eq_add, two_smul]
        rw [heq, norm_smul, hv, Real.norm_of_nonneg (by norm_num)]; norm_num
      have hle1 : ‖yR - yL‖ ≤ 1 := by simpa [Complex.dist_eq] using hM.2.1 yR hyR.1 yL hyL.1
      linarith
    · exact hDgt
  set α : ℝ := yL' / D
  set β : ℝ := yR' / D
  have hα0 : 0 < α := div_pos hyL'0 hD_pos
  have hβ0 : 0 < β := div_pos hyR'0 hD_pos
  have hlin : -u = α • wR + β • wL := by
    have hbR := hbasis wR
    have hbL := hbasis wL
    have huR : dot2 u wR = -xR := by dsimp only [xR]; ring
    have huL : dot2 u wL = -xL := by dsimp only [xL]; ring
    have hvL' : dot2 v wL = -yL' := by dsimp only [yL']; ring
    rw [hbR, hbL, huR, huL, hvL']
    change -u = α • ((-xR) • u + yR' • v) + β • ((-xL) • u + (-yL') • v)
    have hcoeff_u : α * (-xR) + β * (-xL) = -1 := by
      dsimp only [α, β]; field_simp [hD_pos.ne']; dsimp only [D]; ring
    have hcoeff_v : α * yR' + β * (-yL') = 0 := by
      dsimp only [α, β]; field_simp [hD_pos.ne']; ring
    calc
      -u = (-1 : ℝ) • u + (0 : ℝ) • v := by simp
      _ = (α * (-xR) + β * (-xL)) • u + (α * yR' + β * (-yL')) • v := by rw [hcoeff_u, hcoeff_v]
      _ = α • ((-xR) • u + yR' • v) + β • ((-xL) • u + (-yL') • v) := by
        simp only [add_smul, smul_add, smul_smul]; abel
  have hsum_ge1 : 1 ≤ α + β := by
    have htri : ‖-u‖ ≤ ‖α • wR‖ + ‖β • wL‖ := by rw [hlin]; exact norm_add_le _ _
    rw [norm_neg, hu, norm_smul, norm_smul, hwR1, hwL1, Real.norm_of_nonneg hα0.le,
      Real.norm_of_nonneg hβ0.le, mul_one, mul_one] at htri
    exact htri
  apply hnot
  apply hM.2.2 (p - u)
  intro x hxM
  have hR_le : ‖wR - (x - p)‖ ^ 2 ≤ 1 := by
    have h1 : ‖yR - x‖ ≤ 1 := by simpa [Complex.dist_eq] using hM.2.1 yR hyR.1 x hxM
    have heq : wR - (x - p) = yR - x := by dsimp only [wR]; ring
    rw [heq]; nlinarith [norm_nonneg (yR - x)]
  have hL_le : ‖wL - (x - p)‖ ^ 2 ≤ 1 := by
    have h1 : ‖yL - x‖ ≤ 1 := by simpa [Complex.dist_eq] using hM.2.1 yL hyL.1 x hxM
    have heq : wL - (x - p) = yL - x := by dsimp only [wL]; ring
    rw [heq]; nlinarith [norm_nonneg (yL - x)]
  rw [norm_sub_sq_dot2, hwR1] at hR_le
  rw [norm_sub_sq_dot2, hwL1] at hL_le
  have hdR : ‖x - p‖ ^ 2 / 2 ≤ dot2 wR (x - p) := by linarith
  have hdL : ‖x - p‖ ^ 2 / 2 ≤ dot2 wL (x - p) := by linarith
  have hd_neg : ‖x - p‖ ^ 2 / 2 ≤ dot2 (-u) (x - p) := by
    rw [hlin, dot2_add_left, dot2_smul_left, dot2_smul_left]
    have h1 : α * (‖x - p‖ ^ 2 / 2) ≤ α * dot2 wR (x - p) := mul_le_mul_of_nonneg_left hdR hα0.le
    have h2 : β * (‖x - p‖ ^ 2 / 2) ≤ β * dot2 wL (x - p) := mul_le_mul_of_nonneg_left hdL hβ0.le
    have h3 : 0 ≤ ‖x - p‖ ^ 2 / 2 := by positivity
    nlinarith
  have hsq : ‖(p - u) - x‖ ^ 2 ≤ 1 := by
    have heq : (p - u) - x = (-u) - (x - p) := by ring
    rw [heq, norm_sub_sq_dot2, norm_neg, hu]
    linarith
  rw [Complex.dist_eq]
  nlinarith [norm_nonneg ((p - u) - x)]

theorem IsOrbiform.constant_width {M : Set Plane} (hM : IsOrbiform M) {u : Plane} (hu : ‖u‖ = 1) :
    supportFn M u + supportFn M (-u) = 1 := by
  obtain ⟨p, hp, hpeq, hpmax⟩ := hM.exists_support_point u
  obtain ⟨q, hq, hqeq, _⟩ := hM.exists_support_point (-u)
  apply le_antisymm
  · rw [← hpeq, ← hqeq, dot2_neg_left]
    have h1 : dot2 u p - dot2 u q = dot2 u (p - q) := (dot2_sub_right u p q).symm
    have h2 : dot2 u (p - q) ≤ ‖p - q‖ := dot2_le_norm_of_unit hu (p - q)
    have h3 : ‖p - q‖ ≤ 1 := by simpa [Complex.dist_eq] using hM.2.1 p hp q hq
    linarith
  · have hmem : p - u ∈ M := hM.sub_unit_mem_of_support hu hp hpmax
    have hle : dot2 (-u) (p - u) ≤ supportFn M (-u) := hM.dot2_le_supportFn (-u) hmem
    have hval : dot2 (-u) (p - u) = 1 - dot2 u p := by
      rw [dot2_neg_left, dot2_sub_right, dot2_self, hu]; ring
    linarith

lemma IsOrbiform.hAng_add_pi {M : Set Plane} (hM : IsOrbiform M) (θ : ℝ) :
    hAng M θ + hAng M (θ + Real.pi) = 1 := by
  unfold hAng
  rw [unitVec_add_pi]
  exact hM.constant_width (norm_unitVec θ)

lemma IsOrbiform.hAng_periodic {M : Set Plane} (θ : ℝ) :
    hAng M (θ + 2 * Real.pi) = hAng M θ := by
  unfold hAng unitVec
  simp [Real.cos_add_two_pi, Real.sin_add_two_pi]


lemma IsOrbiform.supportFn_add_le {M : Set Plane} (hM : IsOrbiform M) (u v : Plane) :
    supportFn M (u + v) ≤ supportFn M u + supportFn M v := by
  obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point (u + v)
  rw [← hpeq, dot2_add_left]
  exact add_le_add (hM.dot2_le_supportFn u hp) (hM.dot2_le_supportFn v hp)

lemma IsOrbiform.supportFn_smul {M : Set Plane} (hM : IsOrbiform M) {t : ℝ} (ht : 0 ≤ t) (u : Plane) :
    supportFn M (t • u) = t * supportFn M u := by
  obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point (t • u)
  obtain ⟨q, hq, hqeq, _⟩ := hM.exists_support_point u
  apply le_antisymm
  · rw [← hpeq, dot2_smul_left]; exact mul_le_mul_of_nonneg_left (hM.dot2_le_supportFn u hp) ht
  · have h1 := hM.dot2_le_supportFn (t • u) hq
    rw [dot2_smul_left, hqeq] at h1; exact h1

theorem IsOrbiform.hAng_sublinear {M : Set Plane} (hM : IsOrbiform M) (θ d1 d2 : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hsum : d1 + d2 < Real.pi) :
    0 ≤ Real.sin d2 * hAng M (θ - d1) - Real.sin (d1 + d2) * hAng M θ + Real.sin d1 * hAng M (θ + d2) := by
  have hs1 : 0 < Real.sin d1 := Real.sin_pos_of_pos_of_lt_pi hd1 (by linarith)
  have hs2 : 0 < Real.sin d2 := Real.sin_pos_of_pos_of_lt_pi hd2 (by linarith)
  have hs12 : 0 < Real.sin (d1 + d2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hsum
  have hvec : Real.sin (d1 + d2) • unitVec θ =
      Real.sin d2 • unitVec (θ - d1) + Real.sin d1 • unitVec (θ + d2) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, unitVec_re, smul_eq_mul,
        Real.sin_add, Real.cos_sub, Real.cos_add]; ring
    · simp only [Complex.add_im, Complex.smul_im, unitVec_im, smul_eq_mul,
        Real.sin_add, Real.sin_sub, Real.sin_add]; ring
  have hle : supportFn M (Real.sin (d1 + d2) • unitVec θ) ≤
      supportFn M (Real.sin d2 • unitVec (θ - d1)) + supportFn M (Real.sin d1 • unitVec (θ + d2)) := by
    rw [hvec]; exact hM.supportFn_add_le _ _
  rw [hM.supportFn_smul hs12.le, hM.supportFn_smul hs2.le, hM.supportFn_smul hs1.le] at hle
  unfold hAng; linarith

theorem IsOrbiform.abs_supportFn_sub_le {M : Set Plane} (hM : IsOrbiform M) {R : ℝ}
    (hR : ∀ p ∈ M, ‖p‖ ≤ R) (u v : Plane) :
    |supportFn M u - supportFn M v| ≤ R * ‖u - v‖ := by
  have h1 : ∀ a b : Plane, supportFn M a - supportFn M b ≤ R * ‖a - b‖ := by
    intro a b
    obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point a
    have hbp : dot2 b p ≤ supportFn M b := hM.dot2_le_supportFn b hp
    have hd : dot2 (a - b) p ≤ ‖a - b‖ * ‖p‖ := dot2_le_norm_mul_norm (a - b) p
    rw [dot2_sub_left] at hd
    have hRp : ‖a - b‖ * ‖p‖ ≤ ‖a - b‖ * R := mul_le_mul_of_nonneg_left (hR p hp) (norm_nonneg _)
    linarith
  rw [abs_le]
  refine ⟨?_, h1 u v⟩
  have := h1 v u
  rw [norm_sub_rev] at this
  linarith

lemma norm_unitVec_sub_le (θ₁ θ₂ : ℝ) : ‖unitVec θ₁ - unitVec θ₂‖ ≤ |θ₁ - θ₂| := by
  have hsq : ‖unitVec θ₁ - unitVec θ₂‖ ^ 2 = (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    rw [norm_sub_sq_dot2, norm_unitVec, norm_unitVec]
    have hdot : dot2 (unitVec θ₁) (unitVec θ₂) = Real.cos (θ₁ - θ₂) := by
      simp [dot2, unitVec, Real.cos_sub]
    have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      have h2 : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
      rw [h2] at h
      nlinarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
    rw [hdot, hcos]; ring
  have habs : ‖unitVec θ₁ - unitVec θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num)] at h1
    exact h1
  rw [habs]
  have hsin : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

theorem IsOrbiform.abs_hAng_sub_le {M : Set Plane} (hM : IsOrbiform M) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ p ∈ M, ‖p‖ ≤ R) (θ₁ θ₂ : ℝ) :
    |hAng M θ₁ - hAng M θ₂| ≤ R * |θ₁ - θ₂| :=
  (hM.abs_supportFn_sub_le hR (unitVec θ₁) (unitVec θ₂)).trans
    (mul_le_mul_of_nonneg_left (norm_unitVec_sub_le θ₁ θ₂) hR0)

lemma IsOrbiform.continuous_hAng {M : Set Plane} (hM : IsOrbiform M) :
    Continuous (hAng M) := by
  obtain ⟨R, hR⟩ := hM.isBounded.subset_closedBall (0 : Plane)
  set R' := max R 0
  have hR' : ∀ p ∈ M, ‖p‖ ≤ R' := fun p hp =>
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp : ‖p‖ ≤ R).trans (le_max_left _ _)
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (R' + 1), by positivity, fun θ' hθ' => ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  have h1 := hM.abs_hAng_sub_le (le_max_right R 0) hR' θ' θ
  have h2 : R' * |θ' - θ| < (R' + 1) * (ε / (R' + 1)) := by
    have hlt : |θ' - θ| < ε / (R' + 1) := hθ'
    have hR0 : 0 ≤ R' := le_max_right R 0
    nlinarith [abs_nonneg (θ' - θ)]
  rw [mul_div_cancel₀ _ (by linarith [le_max_right R 0])] at h2
  linarith

lemma IsOrbiform.hAng_trans {M : Set Plane} (hM : IsOrbiform M) (t : Plane) (α : ℝ) :
    hAng (transIso t '' M) α = hAng M α + dot2 (unitVec α) t := by
  have hMt := hM.image_isometry (transIso t)
  obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point (unitVec α)
  apply le_antisymm
  · rw [hAng, hMt.supportFn_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    simp only [transIso_apply, dot2_add_right]
    unfold hAng
    linarith [hM.dot2_le_supportFn (unitVec α) hx]
  · have hmem : p + t ∈ transIso t '' M := ⟨p, hp, rfl⟩
    have hle := hMt.dot2_le_supportFn (unitVec α) hmem
    rw [dot2_add_right, hpeq] at hle
    exact hle

lemma IsOrbiform.hAng_rot {M : Set Plane} (hM : IsOrbiform M) (φ α : ℝ) :
    hAng (rotIso φ '' M) α = hAng M (α - φ) := by
  have hMr := hM.image_isometry (rotIso φ)
  obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point (unitVec (α - φ))
  apply le_antisymm
  · rw [hAng, hMr.supportFn_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [dot2_unitVec_rotIso]
    exact hM.dot2_le_supportFn (unitVec (α - φ)) hx
  · have hmem : rotIso φ p ∈ rotIso φ '' M := ⟨p, hp, rfl⟩
    have hle := hMr.dot2_le_supportFn (unitVec α) hmem
    rw [dot2_unitVec_rotIso, hpeq] at hle
    exact hle

lemma IsOrbiform.hAng_refl {M : Set Plane} (hM : IsOrbiform M) (θ α : ℝ) :
    hAng (reflIso θ '' M) α = hAng M (2 * θ - α) := by
  have hMr := hM.image_isometry (reflIso θ)
  obtain ⟨p, hp, hpeq, _⟩ := hM.exists_support_point (unitVec (2 * θ - α))
  apply le_antisymm
  · rw [hAng, hMr.supportFn_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [dot2_unitVec_reflIso]
    exact hM.dot2_le_supportFn (unitVec (2 * θ - α)) hx
  · have hmem : reflIso θ p ∈ reflIso θ '' M := ⟨p, hp, rfl⟩
    have hle := hMr.dot2_le_supportFn (unitVec α) hmem
    rw [dot2_unitVec_reflIso, hpeq] at hle
    exact hle


def regHex : Set Plane :=
  {p : Plane |
    dot2 (unitVec 0) p ≤ 1 / 2 ∧
    dot2 (unitVec (Real.pi / 3)) p ≤ 1 / 2 ∧
    dot2 (unitVec (2 * Real.pi / 3)) p ≤ 1 / 2 ∧
    dot2 (unitVec Real.pi) p ≤ 1 / 2 ∧
    dot2 (unitVec (-2 * Real.pi / 3)) p ≤ 1 / 2 ∧
    dot2 (unitVec (-Real.pi / 3)) p ≤ 1 / 2}

lemma regHex_norm_le {p : Plane} (hp : p ∈ regHex) : ‖p‖ ≤ 1 / Real.sqrt 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  have hx1 : p.re ≤ 1 / 2 := by simpa [dot2, unitVec] using h0
  have hx2 : -(1 / 2 : ℝ) ≤ p.re := by
    have : -p.re ≤ 1 / 2 := by simpa [dot2, unitVec] using h3
    linarith
  have hcos60 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin60 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hcos120 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, hcos60]
  have hsin120 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hsin60]
  have ha1 : (1 / 2) * p.re + (Real.sqrt 3 / 2) * p.im ≤ 1 / 2 := by
    simpa [dot2, unitVec, hcos60, hsin60] using h1
  have ha2 : -(1 / 2) * p.re + (Real.sqrt 3 / 2) * p.im ≤ 1 / 2 := by
    simpa [dot2, unitVec, hcos120, hsin120] using h2
  have ha4 : -(1 / 2) * p.re - (Real.sqrt 3 / 2) * p.im ≤ 1 / 2 := by
    rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring] at h4
    simp only [dot2_apply, unitVec_re, unitVec_im, Real.cos_neg, Real.sin_neg, hcos120, hsin120] at h4
    linarith
  have ha5 : (1 / 2) * p.re - (Real.sqrt 3 / 2) * p.im ≤ 1 / 2 := by
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring] at h5
    simp only [dot2_apply, unitVec_re, unitVec_im, Real.cos_neg, Real.sin_neg, hcos60, hsin60] at h5
    linarith
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have habs_x : |p.re| ≤ 1 / 2 := abs_le.mpr ⟨hx2, hx1⟩
  have habs_y : Real.sqrt 3 * |p.im| ≤ 1 - |p.re| := by
    rcases le_total 0 p.re with hxp | hxn <;> rcases le_total 0 p.im with hyp | hyn
    · rw [abs_of_nonneg hxp, abs_of_nonneg hyp]; linarith
    · rw [abs_of_nonneg hxp, abs_of_nonpos hyn]; linarith
    · rw [abs_of_nonpos hxn, abs_of_nonneg hyp]; linarith
    · rw [abs_of_nonpos hxn, abs_of_nonpos hyn]; linarith
  have hsq : ‖p‖ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_div, inv_pow, hs3sq]
    have hy2 : 3 * p.im ^ 2 ≤ (1 - |p.re|) ^ 2 := by
      have h1 : (Real.sqrt 3 * |p.im|) ^ 2 ≤ (1 - |p.re|) ^ 2 := by
        have hnn : 0 ≤ Real.sqrt 3 * |p.im| := mul_nonneg hs3.le (abs_nonneg p.im)
        rw [sq, sq]
        exact mul_le_mul habs_y habs_y hnn (by linarith [habs_x])
      rw [mul_pow, hs3sq, sq_abs] at h1; exact h1
    have hx_sq : p.re * p.re = |p.re| ^ 2 := by rw [sq_abs]; ring
    have hy_sq : p.im * p.im = p.im ^ 2 := by ring
    nlinarith only [hy2, habs_x, abs_nonneg p.re, hx_sq, hy_sq]
  have hinv0 : 0 ≤ 1 / Real.sqrt 3 := by positivity
  nlinarith [norm_nonneg p]

noncomputable def hexDiscrepancy (M : Set Plane) (φ : ℝ) : ℝ :=
  (hAng M (-φ) - 1 / 2) - (hAng M (Real.pi / 3 - φ) - 1 / 2) + (hAng M (2 * Real.pi / 3 - φ) - 1 / 2)

theorem IsOrbiform.inscribed_regHex_of_discrepancy_zero {M : Set Plane} (hM : IsOrbiform M)
    {φ : ℝ} (hT : hexDiscrepancy M φ = 0) :
    ∃ t : Plane,
      (transIso t '' (rotIso φ '' M)) ⊆ regHex ∧
      (∀ γ : ℝ, hAng (transIso t '' (rotIso φ '' M)) γ =
        hAng M (γ - φ)
        - (Real.cos γ - Real.sin γ / Real.sqrt 3) * (hAng M (-φ) - 1 / 2)
        - (2 * Real.sin γ / Real.sqrt 3) * (hAng M (Real.pi / 3 - φ) - 1 / 2)) ∧
      (∀ γ : ℝ, hAng (transIso t '' (rotIso φ '' M)) γ =
        hAng M (γ - φ)
        - (Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng M (Real.pi / 3 - φ) - 1 / 2)
        - (-Real.cos γ + Real.sin γ / Real.sqrt 3) * (hAng M (2 * Real.pi / 3 - φ) - 1 / 2)) := by
  set d0 : ℝ := hAng M (-φ) - 1 / 2
  set d1 : ℝ := hAng M (Real.pi / 3 - φ) - 1 / 2
  set d2 : ℝ := hAng M (2 * Real.pi / 3 - φ) - 1 / 2
  have hd_rel : d0 - d1 + d2 = 0 := hT
  set t : Plane := ⟨-d0, (d0 - 2 * d1) / Real.sqrt 3⟩
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hF1 : ∀ γ : ℝ, hAng (transIso t '' (rotIso φ '' M)) γ =
      hAng M (γ - φ) - (Real.cos γ - Real.sin γ / Real.sqrt 3) * d0 - (2 * Real.sin γ / Real.sqrt 3) * d1 := by
    intro γ
    rw [(hM.image_isometry (rotIso φ)).hAng_trans t γ, hM.hAng_rot φ γ]
    simp only [dot2_apply, unitVec_re, unitVec_im, t]
    field_simp [hs3]; ring
  have hF2 : ∀ γ : ℝ, hAng (transIso t '' (rotIso φ '' M)) γ =
      hAng M (γ - φ) - (Real.cos γ + Real.sin γ / Real.sqrt 3) * d1 - (-Real.cos γ + Real.sin γ / Real.sqrt 3) * d2 := by
    intro γ
    rw [hF1 γ]
    have hd0_eq : d0 = d1 - d2 := by linarith
    rw [hd0_eq]; field_simp [hs3]; ring
  have hMt : IsOrbiform (transIso t '' (rotIso φ '' M)) :=
    (hM.image_isometry (rotIso φ)).image_isometry (transIso t)
  have h0 : hAng (transIso t '' (rotIso φ '' M)) 0 = 1 / 2 := by
    rw [hF1 0]; simp [d0]
  have h1 : hAng (transIso t '' (rotIso φ '' M)) (Real.pi / 3) = 1 / 2 := by
    rw [hF1 (Real.pi / 3), Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hdiv1 : Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 := by field_simp [hs3]
    have hdiv2 : 2 * (Real.sqrt 3 / 2) / Real.sqrt 3 = 1 := by field_simp [hs3]
    rw [hdiv1, hdiv2]; dsimp only [d1]; ring
  have h2 : hAng (transIso t '' (rotIso φ '' M)) (2 * Real.pi / 3) = 1 / 2 := by
    have hcos120 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin120 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hF2 (2 * Real.pi / 3), hcos120, hsin120]
    have hdiv1 : Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 := by field_simp [hs3]
    rw [hdiv1]; dsimp only [d2]; ring
  have h3 : hAng (transIso t '' (rotIso φ '' M)) Real.pi = 1 / 2 := by
    have := hMt.hAng_add_pi 0; rw [zero_add, h0] at this; linarith
  have h4 : hAng (transIso t '' (rotIso φ '' M)) (-2 * Real.pi / 3) = 1 / 2 := by
    have hper := IsOrbiform.hAng_periodic (M := transIso t '' (rotIso φ '' M)) (-2 * Real.pi / 3)
    have heq : -2 * Real.pi / 3 + 2 * Real.pi = Real.pi / 3 + Real.pi := by ring
    have hw := hMt.hAng_add_pi (Real.pi / 3)
    rw [heq] at hper; linarith
  have h5 : hAng (transIso t '' (rotIso φ '' M)) (-Real.pi / 3) = 1 / 2 := by
    have hper := IsOrbiform.hAng_periodic (M := transIso t '' (rotIso φ '' M)) (-Real.pi / 3)
    have heq : -Real.pi / 3 + 2 * Real.pi = 2 * Real.pi / 3 + Real.pi := by ring
    have hw := hMt.hAng_add_pi (2 * Real.pi / 3)
    rw [heq] at hper; linarith
  refine ⟨t, ?_, hF1, hF2⟩
  intro p hp
  exact ⟨by rw [← h0]; exact hMt.dot2_le_supportFn _ hp,
         by rw [← h1]; exact hMt.dot2_le_supportFn _ hp,
         by rw [← h2]; exact hMt.dot2_le_supportFn _ hp,
         by rw [← h3]; exact hMt.dot2_le_supportFn _ hp,
         by rw [← h4]; exact hMt.dot2_le_supportFn _ hp,
         by rw [← h5]; exact hMt.dot2_le_supportFn _ hp⟩

theorem IsOrbiform.exists_congruent_in_regHex {M : Set Plane} (hM : IsOrbiform M) :
    ∃ g : Plane ≃ᵢ Plane, g '' M ⊆ regHex := by
  have hcont : Continuous (hexDiscrepancy M) := by
    unfold hexDiscrepancy
    have h1 := hM.continuous_hAng
    fun_prop
  have hneg : hexDiscrepancy M (Real.pi / 3) = -hexDiscrepancy M 0 := by
    unfold hexDiscrepancy
    have h1 : Real.pi / 3 - Real.pi / 3 = 0 := by ring
    have h2 : 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
    have h3 : -(Real.pi / 3) + 2 * Real.pi = (2 * Real.pi / 3) + Real.pi := by ring
    have hper := IsOrbiform.hAng_periodic (M := M) (-(Real.pi / 3))
    rw [h3] at hper
    have hcw := hM.hAng_add_pi (2 * Real.pi / 3)
    rw [h1, h2, sub_zero, sub_zero, neg_zero]
    linarith
  have hex_phi : ∃ φ ∈ Icc (0 : ℝ) (Real.pi / 3), hexDiscrepancy M φ = 0 := by
    rcases le_total (hexDiscrepancy M 0) 0 with hle | hge
    · have h0_in : (0 : ℝ) ∈ Icc (hexDiscrepancy M 0) (hexDiscrepancy M (Real.pi / 3)) := ⟨hle, by linarith⟩
      exact intermediate_value_Icc (by positivity) hcont.continuousOn h0_in
    · have h0_in : (0 : ℝ) ∈ Icc (hexDiscrepancy M (Real.pi / 3)) (hexDiscrepancy M 0) := ⟨by linarith, hge⟩
      exact intermediate_value_Icc' (by positivity) hcont.continuousOn h0_in
  obtain ⟨φ, _, hT0⟩ := hex_phi
  obtain ⟨t, hsub, _, _⟩ := hM.inscribed_regHex_of_discrepancy_zero hT0
  refine ⟨(rotIso φ).trans (transIso t), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hsub ⟨rotIso φ x, ⟨x, hx, rfl⟩, rfl⟩


def slantedPal (σ : ℝ) : Set Plane :=
  regHex ∩ {p : Plane | dot2 (unitVec (-Real.pi / 6 + σ)) p ≤ 1 / 2 ∧
    dot2 (unitVec (-5 * Real.pi / 6 + σ)) p ≤ 1 / 2}

private def checkAll64CornerStates : Bool :=
  let bs : List Bool := [false, true]
  bs.all fun bA => bs.all fun bB => bs.all fun bC => bs.all fun bD => bs.all fun bE => bs.all fun bF =>
    let valid := !(bA && bD) && !(bB && bE) && !(bC && bF)
    let hasRot := (!bC && !bE) || (!bD && !bF) || (!bE && !bA) ||
      (!bF && !bB) || (!bA && !bC) || (!bB && !bD)
    !valid || hasRot

private theorem checkAll64CornerStates_true : checkAll64CornerStates = true := by decide

lemma rotIso_k_pi_div_three_regHex (k : ℤ) {p : Plane} (hp : p ∈ regHex) :
    rotIso (k * (Real.pi / 3)) p ∈ regHex := by
  have hmod : ∀ m : ℤ, dot2 (unitVec (m * (Real.pi / 3))) p ≤ 1 / 2 := by
    intro m
    set r : ℤ := m % 6
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
    have hr6 : r < 6 := Int.emod_lt_of_pos m (by decide)
    have hm_eq : (m : ℝ) * (Real.pi / 3) = (r : ℝ) * (Real.pi / 3) + (m / 6 : ℤ) * (2 * Real.pi) := by
      have hdiv : m = 6 * (m / 6) + r := by dsimp only [r]; omega
      have hdivR : (m : ℝ) = 6 * (m / 6 : ℤ) + (r : ℝ) := by exact_mod_cast hdiv
      rw [hdivR]; ring
    have hu : unitVec (m * (Real.pi / 3)) = unitVec (r * (Real.pi / 3)) := by
      rw [hm_eq]; apply Complex.ext
      · simp [unitVec, Real.cos_add_int_mul_two_pi]
      · simp [unitVec, Real.sin_add_int_mul_two_pi]
    rw [hu]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> rw [h]
    · simpa using h0
    · simpa using h1
    · simpa [show (2 : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 by ring] using h2
    · simpa [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring] using h3
    · have : unitVec ((4 : ℤ) * (Real.pi / 3)) = unitVec (-2 * Real.pi / 3) := by
        have : ((4 : ℤ) : ℝ) * (Real.pi / 3) = -2 * Real.pi / 3 + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [this]; apply Complex.ext <;> simp [unitVec]
      rw [this]; exact h4
    · have : unitVec ((5 : ℤ) * (Real.pi / 3)) = unitVec (-Real.pi / 3) := by
        have : ((5 : ℤ) : ℝ) * (Real.pi / 3) = -Real.pi / 3 + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [this]; apply Complex.ext <;> simp [unitVec]
      rw [this]; exact h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dot2_unitVec_rotIso, show (0 : ℝ) - k * (Real.pi / 3) = ((-k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (-k)
  · rw [dot2_unitVec_rotIso, show Real.pi / 3 - k * (Real.pi / 3) = ((1 - k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (1 - k)
  · rw [dot2_unitVec_rotIso, show 2 * Real.pi / 3 - k * (Real.pi / 3) = ((2 - k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (2 - k)
  · rw [dot2_unitVec_rotIso, show Real.pi - k * (Real.pi / 3) = ((3 - k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (3 - k)
  · rw [dot2_unitVec_rotIso, show -2 * Real.pi / 3 - k * (Real.pi / 3) = ((-2 - k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (-2 - k)
  · rw [dot2_unitVec_rotIso, show -Real.pi / 3 - k * (Real.pi / 3) = ((-1 - k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (-1 - k)

theorem IsOrbiform.exists_congruent_in_slantedPal {M : Set Plane} (hM : IsOrbiform M) (σ : ℝ) :
    ∃ g : Plane ≃ᵢ Plane, g '' M ⊆ slantedPal σ := by
  obtain ⟨g0, hg0⟩ := hM.exists_congruent_in_regHex
  set O : Set Plane := g0 '' M
  have hO : IsOrbiform O := hM.image_isometry g0
  let αA := Real.pi / 2 + σ
  let αB := Real.pi / 6 + σ
  let αC := -Real.pi / 6 + σ
  let αD := -Real.pi / 2 + σ
  let αE := -5 * Real.pi / 6 + σ
  let αF := 5 * Real.pi / 6 + σ
  have hopp : ∀ α : ℝ, ¬(1 / 2 < hAng O α ∧ 1 / 2 < hAng O (α + Real.pi)) := fun α h => by
    linarith [hO.hAng_add_pi α]
  have hAD : ¬(1 / 2 < hAng O αA ∧ 1 / 2 < hAng O αD) := by
    have heq : αA = αD + Real.pi := by dsimp only [αA, αD]; ring
    intro ⟨h1, h2⟩; exact hopp αD ⟨h2, heq ▸ h1⟩
  have hBE : ¬(1 / 2 < hAng O αB ∧ 1 / 2 < hAng O αE) := by
    have heq : αB = αE + Real.pi := by dsimp only [αB, αE]; ring
    intro ⟨h1, h2⟩; exact hopp αE ⟨h2, heq ▸ h1⟩
  have hCF : ¬(1 / 2 < hAng O αC ∧ 1 / 2 < hAng O αF) := by
    have heq : αF = αC + Real.pi := by dsimp only [αF, αC]; ring
    intro ⟨h1, h2⟩; exact hopp αC ⟨h1, heq ▸ h2⟩
  have h6 : (hAng O αC ≤ 1 / 2 ∧ hAng O αE ≤ 1 / 2) ∨
      (hAng O αD ≤ 1 / 2 ∧ hAng O αF ≤ 1 / 2) ∨
      (hAng O αE ≤ 1 / 2 ∧ hAng O αA ≤ 1 / 2) ∨
      (hAng O αF ≤ 1 / 2 ∧ hAng O αB ≤ 1 / 2) ∨
      (hAng O αA ≤ 1 / 2 ∧ hAng O αC ≤ 1 / 2) ∨
      (hAng O αB ≤ 1 / 2 ∧ hAng O αD ≤ 1 / 2) := by
    by_contra hnone; push Not at hnone
    rcases lt_or_ge (1 / 2) (hAng O αA) with hA | hA <;>
    rcases lt_or_ge (1 / 2) (hAng O αB) with hB | hB <;>
    rcases lt_or_ge (1 / 2) (hAng O αC) with hC | hC <;>
    rcases lt_or_ge (1 / 2) (hAng O αD) with hD | hD <;>
    rcases lt_or_ge (1 / 2) (hAng O αE) with hE | hE <;>
    rcases lt_or_ge (1 / 2) (hAng O αF) with hF | hF <;>
    first
    | exact hAD ⟨hA, hD⟩ | exact hBE ⟨hB, hE⟩ | exact hCF ⟨hC, hF⟩
    | linarith [hnone.1 hC] | linarith [hnone.2.1 hD] | linarith [hnone.2.2.1 hE]
    | linarith [hnone.2.2.2.1 hF] | linarith [hnone.2.2.2.2.1 hA] | linarith [hnone.2.2.2.2.2 hB]
  have hfinish : ∀ k : ℤ, hAng O (αC - k * (Real.pi / 3)) ≤ 1 / 2 →
      hAng O (αE - k * (Real.pi / 3)) ≤ 1 / 2 →
      ∃ g : Plane ≃ᵢ Plane, g '' M ⊆ slantedPal σ := by
    intro k hCk hEk
    refine ⟨g0.trans (rotIso (k * (Real.pi / 3))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxO : g0 x ∈ O := ⟨x, hx, rfl⟩
    refine ⟨rotIso_k_pi_div_three_regHex k (hg0 hxO), ?_, ?_⟩
    · change dot2 (unitVec αC) (rotIso (k * (Real.pi / 3)) (g0 x)) ≤ 1 / 2
      rw [dot2_unitVec_rotIso]
      exact (hO.dot2_le_supportFn _ hxO).trans hCk
    · change dot2 (unitVec αE) (rotIso (k * (Real.pi / 3)) (g0 x)) ≤ 1 / 2
      rw [dot2_unitVec_rotIso]
      exact (hO.dot2_le_supportFn _ hxO).trans hEk
  have hper_eq : ∀ a b : ℝ, (∃ m : ℤ, a = b + m * (2 * Real.pi)) → hAng O a = hAng O b := by
    rintro a b ⟨m, rfl⟩
    unfold hAng unitVec
    congr 1; apply Complex.ext
    · simp [Real.cos_add_int_mul_two_pi]
    · simp [Real.sin_add_int_mul_two_pi]
  rcases h6 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hfinish 0 (by simpa using h1) (by simpa using h2)
  · exact hfinish 1 (by rw [hper_eq _ αD ⟨0, by dsimp only [αC, αD]; push_cast; ring⟩]; exact h1)
      (by rw [hper_eq _ αF ⟨-1, by dsimp only [αE, αF]; push_cast; ring⟩]; exact h2)
  · exact hfinish 2 (by rw [hper_eq _ αE ⟨0, by dsimp only [αC, αE]; push_cast; ring⟩]; exact h1)
      (by rw [hper_eq _ αA ⟨-1, by dsimp only [αE, αA]; push_cast; ring⟩]; exact h2)
  · exact hfinish 3 (by rw [hper_eq _ αF ⟨-1, by dsimp only [αC, αF]; push_cast; ring⟩]; exact h1)
      (by rw [hper_eq _ αB ⟨-1, by dsimp only [αE, αB]; push_cast; ring⟩]; exact h2)
  · exact hfinish 4 (by rw [hper_eq _ αA ⟨-1, by dsimp only [αC, αA]; push_cast; ring⟩]; exact h1)
      (by rw [hper_eq _ αC ⟨-1, by dsimp only [αE, αC]; push_cast; ring⟩]; exact h2)
  · exact hfinish 5 (by rw [hper_eq _ αB ⟨-1, by dsimp only [αC, αB]; push_cast; ring⟩]; exact h1)
      (by rw [hper_eq _ αD ⟨-1, by dsimp only [αE, αD]; push_cast; ring⟩]; exact h2)

end C13b
