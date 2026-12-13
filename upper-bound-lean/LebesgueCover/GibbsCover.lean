module

public import LebesgueCover.GibbsODE


@[expose] public section

open Set Real Complex Metric
open scoped ENNReal

namespace C13b


lemma degToRad_nC : degToRad (-142253) 5000 = -Real.pi / 6 + σ_rad := by
  unfold σ_rad; unfold degToRad; ring

lemma degToRad_nE : degToRad (-742253) 5000 = -5 * Real.pi / 6 + σ_rad := by
  unfold σ_rad; unfold degToRad; ring

lemma slantedPal_iff_cuts {O : Set Plane} :
    O ⊆ slantedPal σ_rad ↔
      O ⊆ regHex ∧ (∀ z ∈ O, dot2 nC_R z ≤ 1 / 2) ∧ (∀ z ∈ O, dot2 nE_R z ≤ 1 / 2) := by
  constructor
  · intro h
    refine ⟨fun z hz => (h hz).1,
      fun z hz => by unfold nC_R; rw [degToRad_nC]; exact (h hz).2.1,
      fun z hz => by unfold nE_R; rw [degToRad_nE]; exact (h hz).2.2⟩
  · intro ⟨hH, hC, hE⟩ z hz
    exact ⟨hH hz, by rw [← degToRad_nC]; exact hC z hz, by rw [← degToRad_nE]; exact hE z hz⟩

lemma tri_cone_dot_le {n1 n2 v1 v2 v3 q w : Plane}
    (hdet : cross2 n1 n2 ≠ 0)
    (hv3_1 : dot2 n1 v3 = 1 / 2) (hv3_2 : dot2 n2 v3 = 1 / 2)
    (hv1_2 : dot2 n2 v1 = 1 / 2) (hv2_1 : dot2 n1 v2 = 1 / 2)
    (hv1_pos : 0 < dot2 n1 (v1 - v3)) (hv2_neg : dot2 n2 (v2 - v3) < 0)
    (hq1 : 1 / 2 ≤ dot2 n1 q) (hq2 : dot2 n2 q ≤ 1 / 2)
    (hw1 : dot2 w (v1 - v3) ≤ 0) (hw2 : dot2 w (v2 - v3) ≤ 0) :
    dot2 w q ≤ dot2 w v3 := by
  set α := dot2 n1 (q - v3) / dot2 n1 (v1 - v3)
  set β := dot2 n2 (q - v3) / dot2 n2 (v2 - v3)
  have hα0 : 0 ≤ α := div_nonneg (by rw [dot2_sub_right, hv3_1]; linarith only [hq1]) hv1_pos.le
  have hβ0 : 0 ≤ β := div_nonneg_of_nonpos (by rw [dot2_sub_right, hv3_2]; linarith only [hq2]) hv2_neg.le
  have hbasis : q - v3 = α • (v1 - v3) + β • (v2 - v3) := by
    have hd1 : dot2 n1 (q - v3) = dot2 n1 (α • (v1 - v3) + β • (v2 - v3)) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
        show dot2 n1 (v2 - v3) = 0 by rw [dot2_sub_right, hv2_1, hv3_1, sub_self],
        mul_zero, add_zero, div_mul_cancel₀ _ hv1_pos.ne']
    have hd2 : dot2 n2 (q - v3) = dot2 n2 (α • (v1 - v3) + β • (v2 - v3)) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
        show dot2 n2 (v1 - v3) = 0 by rw [dot2_sub_right, hv1_2, hv3_2, sub_self],
        mul_zero, zero_add, div_mul_cancel₀ _ hv2_neg.ne]
    set d := (q - v3) - (α • (v1 - v3) + β • (v2 - v3))
    have hz1 : dot2 n1 d = 0 := by rw [dot2_sub_right, hd1, sub_self]
    have hz2 : dot2 n2 d = 0 := by rw [dot2_sub_right, hd2, sub_self]
    unfold dot2 at hz1 hz2
    have hdx : cross2 n1 n2 * d.re = 0 := by unfold cross2; linear_combination n2.im * hz1 - n1.im * hz2
    have hdy : cross2 n1 n2 * d.im = 0 := by unfold cross2; linear_combination -n2.re * hz1 + n1.re * hz2
    have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet) ((mul_eq_zero.mp hdy).resolve_left hdet)
    linear_combination hd0
  have hsub : dot2 w q - dot2 w v3 = α * dot2 w (v1 - v3) + β * dot2 w (v2 - v3) := by
    rw [← dot2_sub_right, hbasis, dot2_add_right, dot2_smul_right, dot2_smul_right]
  linarith only [hsub, mul_nonpos_of_nonneg_of_nonpos hα0 hw1, mul_nonpos_of_nonneg_of_nonpos hβ0 hw2]

lemma conic_decomp_2d {v1 v2 w : Plane} (hdet : cross2 v1 v2 ≠ 0) :
    w = (cross2 w v2 / cross2 v1 v2) • v1 + (cross2 v1 w / cross2 v1 v2) • v2 := by
  unfold cross2 at hdet ⊢
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring

lemma D1_on_CD_DE : dot2 nCD_R D1_R = 1 / 2 ∧ dot2 nDE_R D1_R = 1 / 2 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · unfold dot2 nCD_R D1_R unitVec
    rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
    field_simp [hs3]; ring
  · unfold dot2 nDE_R D1_R unitVec
    rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
    field_simp [hs3]; ring

lemma F1_B1_on_hex :
    dot2 nEF_R F1_R = 1 / 2 ∧ dot2 nFA_R F1_R = 1 / 2 ∧
    dot2 nAB_R B1_R = 1 / 2 ∧ dot2 nBC_R B1_R = 1 / 2 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨by unfold dot2 nEF_R F1_R unitVec; simp, ?_, ?_, by unfold dot2 nBC_R B1_R unitVec; simp⟩
  · unfold dot2 nFA_R F1_R unitVec
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hs3]; ring
  · unfold dot2 nAB_R B1_R unitVec
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp [hs3]; ring

lemma reflIso_regHex_pres (k : ℤ) {p : Plane} (hp : p ∈ regHex) :
    reflIso (k * (Real.pi / 6)) p ∈ regHex := by
  have hdot : ∀ α : ℝ, dot2 (unitVec α) (reflIso (k * (Real.pi / 6)) p) =
      dot2 (unitVec (k * (Real.pi / 3) - α)) p := by
    intro α
    simp only [reflIso_apply, dot2_apply, unitVec_re, unitVec_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    rw [show 2 * ((k : ℝ) * (Real.pi / 6)) = (k : ℝ) * (Real.pi / 3) by ring,
      Real.cos_sub, Real.sin_sub]
    ring
  have hmod : ∀ m : ℤ, dot2 (unitVec (m * (Real.pi / 3))) p ≤ 1 / 2 := by
    intro m
    set r : ℤ := m % 6
    have hr0 : 0 ≤ r := Int.emod_nonneg m (by decide)
    have hr6 : r < 6 := Int.emod_lt_of_pos m (by decide)
    have hm_eq : (m : ℝ) * (Real.pi / 3) = (r : ℝ) * (Real.pi / 3) + (m / 6 : ℤ) * (2 * Real.pi) := by
      have hdiv : m = 6 * (m / 6) + r := by dsimp only [r]; omega
      have hdivR : (m : ℝ) = 6 * (m / 6 : ℤ) + (r : ℝ) := by exact_mod_cast hdiv
      rw [hdivR]; ring
    have hu : unitVec (m * (Real.pi / 3)) = unitVec (r * (Real.pi / 3)) :=
      unitVec_eq_of_sub_int_mul_two_pi (m / 6) (by linarith only [hm_eq])
    rw [hu]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> rw [h]
    · simpa using h0
    · simpa using h1
    · simpa [show (2 : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 by ring] using h2
    · simpa [show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring] using h3
    · have : unitVec ((4 : ℤ) * (Real.pi / 3)) = unitVec (-2 * Real.pi / 3) :=
        unitVec_eq_of_sub_int_mul_two_pi 1 (by push_cast; ring)
      rw [this]; exact h4
    · have : unitVec ((5 : ℤ) * (Real.pi / 3)) = unitVec (-Real.pi / 3) :=
        unitVec_eq_of_sub_int_mul_two_pi 1 (by push_cast; ring)
      rw [this]; exact h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdot, show (k : ℝ) * (Real.pi / 3) - 0 = (k : ℝ) * (Real.pi / 3) by ring]; exact hmod k
  · rw [hdot, show (k : ℝ) * (Real.pi / 3) - Real.pi / 3 = ((k - 1 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k - 1)
  · rw [hdot, show (k : ℝ) * (Real.pi / 3) - 2 * Real.pi / 3 = ((k - 2 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k - 2)
  · rw [hdot, show (k : ℝ) * (Real.pi / 3) - Real.pi = ((k - 3 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k - 3)
  · rw [hdot, show (k : ℝ) * (Real.pi / 3) - (-2 * Real.pi / 3) = ((k + 2 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k + 2)
  · rw [hdot, show (k : ℝ) * (Real.pi / 3) - (-Real.pi / 3) = ((k + 1 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]; exact hmod (k + 1)

lemma reflIso_invol (θ : ℝ) (p : Plane) : reflIso θ (reflIso θ p) = p :=
  (reflIso θ).left_inv p

lemma orbiform_contact_points {O : Set Plane} (hO : IsOrbiform O) (hOS : O ⊆ slantedPal σ_rad) :
    (∃ qF ∈ O, dot2 nEF_R qF ≤ 1 / 2 ∧ dot2 nFA_R qF ≤ 1 / 2 ∧ 1 / 2 ≤ dot2 nF_R qF) ∧
    (∃ qB ∈ O, dot2 nAB_R qB ≤ 1 / 2 ∧ dot2 nBC_R qB ≤ 1 / 2 ∧ 1 / 2 ≤ dot2 nB_R qB) ∧
    (∃ qC ∈ O, qC.re = 1 / 2 ∧ C3_R.im ≤ qC.im) ∧
    (∃ qE ∈ O, ∃ t ∈ Icc (0 : ℝ) 1, qE = (1 - t) • E3_R + t • D1_R) ∧
    (∃ qG ∈ O, ∃ t ∈ Icc (0 : ℝ) 1, qG = (1 - t) • G_R + t • D1_R) := by
  have hO1 := one_pos_R
  obtain ⟨hOhex, hC_cut, hE_cut⟩ := slantedPal_iff_cuts.mp hOS
  have hex_qF : ∃ q ∈ O, dot2 nEF_R q ≤ 1 / 2 ∧ dot2 nFA_R q ≤ 1 / 2 ∧ 1 / 2 ≤ dot2 nF_R q := by
    have hnF_eq : nF_R = -nC_R := by
      unfold nF_R nC_R
      rw [show degToRad 757747 5000 = degToRad (-142253) 5000 + Real.pi by unfold degToRad; ring, unitVec_add_pi]
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nF_R
    have hcw : supportFn O nC_R + supportFn O (-nC_R) = 1 :=
      hO.constant_width (norm_unitVec (degToRad (-142253) 5000))
    have hC_le : supportFn O nC_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr hC_cut
    exact ⟨q, hqO, (hOhex hqO).2.2.2.1, (hOhex hqO).2.2.1, by rw [hqeq, hnF_eq]; linarith only [hcw, hC_le]⟩
  have hex_qB : ∃ q ∈ O, dot2 nAB_R q ≤ 1 / 2 ∧ dot2 nBC_R q ≤ 1 / 2 ∧ 1 / 2 ≤ dot2 nB_R q := by
    have hnB_eq : nB_R = -nE_R := by
      unfold nB_R nE_R
      rw [show degToRad 157747 5000 = degToRad (-742253) 5000 + Real.pi by unfold degToRad; ring, unitVec_add_pi]
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nB_R
    have hcw : supportFn O nE_R + supportFn O (-nE_R) = 1 :=
      hO.constant_width (norm_unitVec (degToRad (-742253) 5000))
    have hE_le : supportFn O nE_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr hE_cut
    exact ⟨q, hqO, (hOhex hqO).2.1, (hOhex hqO).1, by rw [hqeq, hnB_eq]; linarith only [hcw, hE_le]⟩
  have hex_qC : ∃ q ∈ O, q.re = 1 / 2 ∧ C3_R.im ≤ q.im := by
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nBC_R
    have hcw : supportFn O nBC_R + supportFn O (-nBC_R) = 1 := hO.constant_width (norm_unitVec 0)
    have hBC_le : supportFn O nBC_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).1
    have hEF_le : supportFn O (-nBC_R) ≤ 1 / 2 := by
      have : -nBC_R = nEF_R := by unfold nBC_R nEF_R; rw [← unitVec_add_pi 0, zero_add]
      rw [this]; exact (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.2.1
    have hqre : q.re = 1 / 2 := by
      have : dot2 nBC_R q = 1 / 2 := by rw [hqeq]; linarith only [hcw, hBC_le, hEF_le]
      simpa [dot2, nBC_R, unitVec] using this
    have hC3_eq : dot2 nBC_R C3_R = 1 / 2 ∧ dot2 nC_R C3_R = 1 / 2 := by
      apply lineInterReal_eq
      have hn : (v2Cross nBCIv nCIv).2 < 0 := by decide +kernel
      have hR : ((v2Cross nBCIv nCIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [(inIv_v2Cross inVec2_nBC inVec2_nC).2, hR]
    have hC3_re : C3_R.re = 1 / 2 := by simpa [dot2, nBC_R, unitVec] using hC3_eq.1
    have hnC_neg : nC_R.im < 0 := by
      have hn : nCIv.2.2 < 0 := by decide +kernel
      have hR : (nCIv.2.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [inVec2_nC.2.2, hR]
    have hq_le : dot2 nC_R q ≤ dot2 nC_R C3_R := by rw [hC3_eq.2]; exact hC_cut q hqO
    have hdiff : nC_R.im * (q.im - C3_R.im) ≤ 0 := by unfold dot2 at hq_le; rw [hqre, hC3_re] at hq_le; linarith only [hq_le]
    exact ⟨q, hqO, hqre, by nlinarith only [hnC_neg, hdiff]⟩
  have hex_qE : ∃ q ∈ O, ∃ t ∈ Icc (0 : ℝ) 1, q = (1 - t) • E3_R + t • D1_R := by
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nDE_R
    have hcw : supportFn O nDE_R + supportFn O (-nDE_R) = 1 := hO.constant_width (norm_unitVec (-2 * Real.pi / 3))
    have hDE_le : supportFn O nDE_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.2.2.1
    have hAB_le : supportFn O (-nDE_R) ≤ 1 / 2 := by
      have : -nDE_R = nAB_R := by
        unfold nDE_R nAB_R; rw [← unitVec_add_pi (-2 * Real.pi / 3), show -2 * Real.pi / 3 + Real.pi = Real.pi / 3 by ring]
      rw [this]; exact (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.1
    have hqDE : dot2 nDE_R q = 1 / 2 := by rw [hqeq]; linarith only [hcw, hDE_le, hAB_le]
    have hE3_eq : dot2 nDE_R E3_R = 1 / 2 ∧ dot2 nE_R E3_R = 1 / 2 := by
      apply lineInterReal_eq
      have hn : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
      have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR]
    have hE3_lt : E3_R.re < D1_R.re := by
      have h : E3Iv.1.2 < D1Iv.1.1 := by decide +kernel
      have hR : (E3Iv.1.2 : ℝ) / (ONE : ℝ) < (D1Iv.1.1 : ℝ) / (ONE : ℝ) := by rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast h
      linarith only [inVec2_E3.1.2, inVec2_D1.1.1, hR]
    set t : ℝ := (q.re - E3_R.re) / (D1_R.re - E3_R.re)
    have hden : 0 < D1_R.re - E3_R.re := by linarith only [hE3_lt]
    have hnDE_ne : nDE_R.im ≠ 0 := by
      have hn : nDEIv.2.2 < 0 := by decide +kernel
      have hR : (nDEIv.2.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [inVec2_nDE.2.2, hR]
    have hq_eq : q = (1 - t) • E3_R + t • D1_R := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, t]; field_simp [hden.ne']; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        have h1 : nDE_R.re * (q.re - E3_R.re) + nDE_R.im * (q.im - E3_R.im) = 0 := by
          unfold dot2 at hqDE hE3_eq; linarith only [hqDE, hE3_eq.1]
        have h2 : nDE_R.re * (D1_R.re - E3_R.re) + nDE_R.im * (D1_R.im - E3_R.im) = 0 := by
          have hD := D1_on_CD_DE.2; unfold dot2 at hD hE3_eq; linarith only [hD, hE3_eq.1]
        have h3 : nDE_R.im * (q.im - ((1 - t) * E3_R.im + t * D1_R.im)) = 0 := by
          have : q.re - E3_R.re = t * (D1_R.re - E3_R.re) := by dsimp only [t]; field_simp [hden.ne']
          linear_combination h1 - t * h2 - nDE_R.re * this
        linarith only [(mul_eq_zero.mp h3).resolve_left hnDE_ne]
    have ht1 : t ≤ 1 := by
      have hp : (v2Dot nCDIv (v2Sub D1Iv E3Iv)).1 > 0 := by decide +kernel
      have h1 : 0 < dot2 nCD_R (D1_R - E3_R) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) (inIv_v2Dot inVec2_nCD (inVec2_sub inVec2_D1 inVec2_E3)).1
      have h2 : dot2 nCD_R q = 1 / 2 + (t - 1) * dot2 nCD_R (D1_R - E3_R) := by
        rw [hq_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right, D1_on_CD_DE.1]; ring
      have hqCD : dot2 nCD_R q ≤ 1 / 2 := (hOhex hqO).2.2.2.2.2
      nlinarith only [hqCD, h1, h2]
    have ht0 : 0 ≤ t := by
      have hn : (v2Dot nEIv (v2Sub D1Iv E3Iv)).2 < 0 := by decide +kernel
      have h1 : dot2 nE_R (D1_R - E3_R) < 0 :=
        lt_of_le_of_lt (inIv_v2Dot inVec2_nE (inVec2_sub inVec2_D1 inVec2_E3)).2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1)
      have h2 : dot2 nE_R q = 1 / 2 + t * dot2 nE_R (D1_R - E3_R) := by
        rw [hq_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right, hE3_eq.2]; ring
      nlinarith only [hE_cut q hqO, h1, h2]
    exact ⟨q, hqO, t, ⟨ht0, ht1⟩, hq_eq⟩
  have hex_qG : ∃ q ∈ O, ∃ t ∈ Icc (0 : ℝ) 1, q = (1 - t) • G_R + t • D1_R := by
    obtain ⟨q, hqO, hqeq, _⟩ := hO.exists_support_point nCD_R
    have hcw : supportFn O nCD_R + supportFn O (-nCD_R) = 1 := hO.constant_width (norm_unitVec (-Real.pi / 3))
    have hCD_le : supportFn O nCD_R ≤ 1 / 2 := (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.2.2.2
    have hFA_le : supportFn O (-nCD_R) ≤ 1 / 2 := by
      have : -nCD_R = nFA_R := by
        unfold nCD_R nFA_R; rw [← unitVec_add_pi (-Real.pi / 3), show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring]
      rw [this]; exact (hO.supportFn_le_iff _ _).mpr fun x hx => (hOhex hx).2.2.1
    have hqCD : dot2 nCD_R q = 1 / 2 := by rw [hqeq]; linarith only [hcw, hCD_le, hFA_le]
    set s : ℝ := dot2 (q - D1_R) uDC_R
    have hq_ray : q = D1_R + s • uDC_R := by
      have hperp : dot2 nCD_R (q - D1_R) = 0 := by rw [dot2_sub_right, hqCD, D1_on_CD_DE.1, sub_self]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc : Real.cos (-Real.pi / 3) = 1 / 2 := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
      have hsi : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      unfold dot2 nCD_R unitVec at hperp; rw [hc, hsi] at hperp
      simp only [Complex.sub_re, Complex.sub_im] at hperp
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, s, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination (1 / 2) * hperp - ((q.re - D1_R.re) / 4) * hs3
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, s, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination (-(Real.sqrt 3 / 2)) * hperp - ((q.im - D1_R.im) / 4) * hs3
    have hs_nn : 0 ≤ s := by
      have hn : (v2Dot nDEIv uDCIv).2 < 0 := by decide +kernel
      have hdot : dot2 nDE_R uDC_R < 0 :=
        lt_of_le_of_lt (inIv_v2Dot inVec2_nDE inVec2_uDC).2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1)
      have h1 : dot2 nDE_R q = 1 / 2 + s * dot2 nDE_R uDC_R := by rw [hq_ray, dot2_add_right, dot2_smul_right, D1_on_CD_DE.2]
      have hqDE : dot2 nDE_R q ≤ 1 / 2 := (hOhex hqO).2.2.2.2.1
      nlinarith only [hqDE, hdot, h1]
    have hF_geom : cross2 nF_R nEF_R ≠ 0 ∧ dot2 nF_R F3_R = 1 / 2 ∧ dot2 nEF_R F3_R = 1 / 2 ∧
        dot2 nEF_R F1_R = 1 / 2 ∧ dot2 nF_R F2_R = 1 / 2 ∧
        0 < dot2 nF_R (F1_R - F3_R) ∧ dot2 nEF_R (F2_R - F3_R) < 0 := by
      have hchk : decide ((v2Cross nFIv nEFIv).1 > 0 && (v2Cross nEFIv nFIv).2 < 0 &&
          (v2Cross nFAIv nFIv).1 > 0 && (v2Dot nFIv (v2Sub F1Iv F3Iv)).1 > 0 &&
          (v2Dot nEFIv (v2Sub F2Iv F3Iv)).2 < 0) = true := by decide +kernel
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hchk
      have h1 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_lt (lt_of_le_of_lt (inIv_v2Cross inVec2_nEF inVec2_nF).2 (div_neg_of_neg_of_pos (by exact_mod_cast hchk.1.1.1.2) hO1)))
      have h2 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hchk.1.1.2) hO1) (inIv_v2Cross inVec2_nFA inVec2_nF).1))
      exact ⟨ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast hchk.1.1.1.1) hO1) (inIv_v2Cross inVec2_nF inVec2_nEF).1),
        h1.2, h1.1, F1_B1_on_hex.1, h2.2,
        lt_of_lt_of_le (div_pos (by exact_mod_cast hchk.1.2) hO1) (inIv_v2Dot inVec2_nF (inVec2_sub inVec2_F1 inVec2_F3)).1,
        lt_of_le_of_lt (inIv_v2Dot inVec2_nEF (inVec2_sub inVec2_F2 inVec2_F3)).2 (div_neg_of_neg_of_pos (by exact_mod_cast hchk.2) hO1)⟩
    have hs_le : s ≤ tG_R := by
      by_contra hgt; push Not at hgt
      obtain ⟨qF, hqFO, hqF_EF, _, hqF_F⟩ := hex_qF
      have hchk : decide ((v2Dot (v2Sub GIv F3Iv) uDCIv).1 > 0 &&
          (v2Dot (v2Sub GIv F3Iv) (v2Sub F3Iv F2Iv)).1 > 0 &&
          (v2Dot (v2Sub GIv F3Iv) (v2Sub F3Iv F1Iv)).1 > 0) = true := by decide +kernel
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hchk
      have hGF_u := lt_of_lt_of_le (div_pos (by exact_mod_cast hchk.1.1) hO1) (inIv_v2Dot (inVec2_sub inVec2_G inVec2_F3) inVec2_uDC).1
      have hGF_2 := lt_of_lt_of_le (div_pos (by exact_mod_cast hchk.1.2) hO1) (inIv_v2Dot (inVec2_sub inVec2_G inVec2_F3) (inVec2_sub inVec2_F3 inVec2_F2)).1
      have hGF_1 := lt_of_lt_of_le (div_pos (by exact_mod_cast hchk.2) hO1) (inIv_v2Dot (inVec2_sub inVec2_G inVec2_F3) (inVec2_sub inVec2_F3 inVec2_F1)).1
      have hle_qF : dot2 (G_R - F3_R) qF ≤ dot2 (G_R - F3_R) F3_R :=
        tri_cone_dot_le hF_geom.1 hF_geom.2.1 hF_geom.2.2.1 hF_geom.2.2.2.1 hF_geom.2.2.2.2.1
          hF_geom.2.2.2.2.2.1 hF_geom.2.2.2.2.2.2 hqF_F hqF_EF
          (by rw [show F1_R - F3_R = -(F3_R - F1_R) by ring, dot2_neg_right]; linarith only [hGF_1])
          (by rw [show F2_R - F3_R = -(F3_R - F2_R) by ring, dot2_neg_right]; linarith only [hGF_2])
      have hGF_norm : ‖G_R - F3_R‖ = 1 := by
        have hv := D1_R - F3_R
        have hdisc_pos : 0 < (2 * dot2 (D1_R - F3_R) uDC_R) ^ 2 - 4 * (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1) := by
          have hp : (ivSub (ivSq (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2))
            (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4)).1 > 0 := by decide +kernel
          have h1 := inIv_sub (inIv_sq (inIv_scaleInt (inIv_v2Dot (inVec2_sub inVec2_D1 inVec2_F3) inVec2_uDC) 2))
            (inIv_scaleInt (inIv_sub (inIv_v2Dot (inVec2_sub inVec2_D1 inVec2_F3) (inVec2_sub inVec2_D1 inVec2_F3)) inIv_one) 4)
          have hR : (0 : ℝ) < ((ivSub (ivSq (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2))
            (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4)).1 : ℝ) / (ONE : ℝ) :=
            div_pos (by exact_mod_cast hp) hO1
          have hR' := lt_of_lt_of_le hR h1.1
          push_cast at hR'; nlinarith only [hR']
        have hu_norm : ‖uDC_R‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; unfold uDC_R; dsimp only
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith only [hs3]
        have hsq : ‖G_R - F3_R‖ ^ 2 = 1 := by
          have hsp : G_R - F3_R = (D1_R - F3_R) + tG_R • uDC_R := by unfold G_R; ring
          rw [hsp, norm_add_sq_dot2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, mul_one,
            dot2_smul_right, ← dot2_self]
          have htG_eq : tG_R ^ 2 + (2 * dot2 (D1_R - F3_R) uDC_R) * tG_R + (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1) = 0 := by
            unfold tG_R; dsimp only
            have hrt := Real.sq_sqrt hdisc_pos.le
            nlinarith only [hrt]
          linarith only [htG_eq]
        nlinarith only [hsq, norm_nonneg (G_R - F3_R)]
      have hdecomp : q - qF = (G_R - F3_R) + (s - tG_R) • uDC_R + (F3_R - qF) := by
        rw [hq_ray]; unfold G_R; simp only [sub_smul]; abel
      have hdot_gt1 : 1 < dot2 (G_R - F3_R) (q - qF) := by
        rw [hdecomp, dot2_add_right, dot2_add_right, dot2_smul_right, dot2_self, hGF_norm, one_pow]
        have h1 : 0 < (s - tG_R) * dot2 (G_R - F3_R) uDC_R := mul_pos (by linarith only [hgt]) hGF_u
        have h2 : 0 ≤ dot2 (G_R - F3_R) (F3_R - qF) := by rw [dot2_sub_right]; linarith only [hle_qF]
        linarith only [h1, h2]
      have hdist : ‖q - qF‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 q hqO qF hqFO
      linarith only [hdot_gt1, dot2_le_norm_of_unit hGF_norm (q - qF), hdist]
    have htG_pos : 0 < tG_R := by
      have hp : tGIv.1 > 0 := by decide +kernel
      linarith only [inIv_tG.1, div_pos (by exact_mod_cast hp : (0 : ℝ) < (tGIv.1 : ℝ)) hO1]
    set t : ℝ := 1 - s / tG_R
    refine ⟨q, hqO, t, ⟨by dsimp only [t]; rw [sub_nonneg, div_le_one htG_pos]; exact hs_le,
      by dsimp only [t]; linarith only [div_nonneg hs_nn htG_pos.le]⟩, ?_⟩
    rw [hq_ray]; unfold G_R
    have h1 : 1 - t = s / tG_R := by dsimp only [t]; ring
    rw [h1, smul_add, smul_smul, div_mul_cancel₀ _ htG_pos.ne']
    have h2 : (1 - t) • D1_R + t • D1_R = D1_R := by rw [← add_smul, sub_add_cancel, one_smul]
    calc D1_R + s • uDC_R = ((1 - t) • D1_R + t • D1_R) + s • uDC_R := by rw [h2]
      _ = (s / tG_R) • D1_R + s • uDC_R + t • D1_R := by rw [← h1]; abel
  exact ⟨hex_qF, hex_qB, hex_qC, hex_qE, hex_qG⟩


def E_H : Set Plane := {z : Plane | planeOff nEHExact < dot2 (planeVec nEHExact) z}

private def nEH_Iv : Vec2Iv := ((nEHExact.1, nEHExact.1), (nEHExact.2.1, nEHExact.2.1))
private def dEH_Iv : Iv := (nEHExact.2.2, nEHExact.2.2)
private def P256 : Int := ONE / 256
private def negEF_Iv : Vec2Iv := v2Neg nEFIv
private def negRefl0RS_Iv : Vec2Iv := (ivNeg uRSIv.1, uRSIv.2)
private def a3_Iv : Iv := ivDiv (v2Cross nEpIv negEF_Iv) (v2Cross nEH_Iv negEF_Iv)
private def b3_Iv : Iv := ivDiv (v2Cross nEH_Iv nEpIv) (v2Cross nEH_Iv negEF_Iv)
private def a4_Iv : Iv := ivDiv (v2Cross negRefl0RS_Iv negEF_Iv) (v2Cross nEH_Iv negEF_Iv)
private def b4_Iv : Iv := ivDiv (v2Cross nEH_Iv negRefl0RS_Iv) (v2Cross nEH_Iv negEF_Iv)
private def ehZBox : Vec2Iv := ((-HALF_IV.2, -(127 * P256)), (-(37 * P256), -(34 * P256)))

private lemma P256_mul_div (k : Int) : ((k * P256 : Int) : ℝ) / (ONE : ℝ) = (k : ℝ) / 256 := by
  have h1 : (ONE : ℝ) = 256 * (P256 : ℝ) := by
    have hi : (ONE : Int) = 256 * P256 := by decide
    exact_mod_cast hi
  have h2 : (P256 : ℝ) ≠ 0 := by
    have hi : P256 ≠ 0 := by decide
    exact_mod_cast hi
  rw [Int.cast_mul, h1]; field_simp [h2]

private lemma P256_neg_mul_div (k : Int) : ((-(k * P256) : Int) : ℝ) / (ONE : ℝ) = -((k : ℝ) / 256) := by
  rw [Int.cast_neg, neg_div, P256_mul_div]

private theorem eh_c1_det : (v2Cross nEH_Iv (v2Sub C3Iv UIv)).1 > 0 := by decide +kernel
private theorem eh_c1_n1 : (v2Cross nE0Iv (v2Sub C3Iv UIv)).1 > 0 := by decide +kernel
private theorem eh_c1_n2 : (v2Cross nEH_Iv nE0Iv).1 > 0 := by decide +kernel
private theorem eh_c2_det : (v2Cross nEH_Iv (v2Sub B3Iv ToldIv)).2 < 0 := by decide +kernel
private theorem eh_c2_n1 : (v2Cross uSTIv (v2Sub B3Iv ToldIv)).2 < 0 := by decide +kernel
private theorem eh_c2_n2 : (v2Cross nEH_Iv uSTIv).2 < 0 := by decide +kernel
private theorem eh_c3_det : (v2Cross nEH_Iv negEF_Iv).1 > 0 := by decide +kernel
private theorem eh_c3_a3 : a3_Iv.1 > 0 := by decide +kernel
private theorem eh_c3_b3 : b3_Iv.1 > 0 := by decide +kernel
private theorem eh_c3_rhs : (ivSub (ivMul a3_Iv dEH_Iv) (ivDivNat b3_Iv 2)).1 > HALF_IV.2 := by decide +kernel
private theorem eh_c4_a4 : a4_Iv.1 > 0 := by decide +kernel
private theorem eh_c4_b4 : b4_Iv.1 > 0 := by decide +kernel
private theorem eh_c4_rhs : (ivAdd (ivSub (ivMul a4_Iv dEH_Iv) (ivDivNat b4_Iv 2)) (v2Dot uRSIv RIv)).1 > 0 := by decide +kernel
private theorem eh_okEH_U : (v2Dot nEH_Iv UIv).2 ≤ nEHExact.2.2 := by decide +kernel
private theorem eh_okEH_T : (v2Dot nEH_Iv ToldIv).2 ≤ nEHExact.2.2 := by decide +kernel
private theorem eh_uST_im : uSTIv.2.2 < 0 := by decide +kernel
private theorem eh_uRS_im : uRSIv.2.2 < 0 := by decide +kernel
private theorem eh_uRS_F1 : (v2Dot uRSIv (v2Sub F1Iv RIv)).2 < 0 := by decide +kernel
private theorem eh_uRS_F3 : (v2Dot uRSIv (v2Sub F3Iv RIv)).2 < 0 := by decide +kernel
private theorem eh_uRS_rF2 :
    (v2Dot uRSIv (v2Sub (ivSub (ivDivNat F2Iv.1 2) (ivMulPos F2Iv.2 S3H_IV),
      ivSub (ivNeg (ivMulPos F2Iv.1 S3H_IV)) (ivDivNat F2Iv.2 2)) RIv)).2 < 0 := by decide +kernel
private theorem eh_nEH_y_neg : nEH_Iv.2.2 < 0 := by decide +kernel
private theorem eh_nEH_x_neg : nEH_Iv.1.2 < 0 := by decide +kernel
private theorem eh_nE_x_neg : nEIv.1.2 < 0 := by decide +kernel
private theorem eh_nE_y_neg : nEIv.2.2 < 0 := by decide +kernel
private theorem eh_y_lt_C3 : (ivDiv (ivAdd dEH_Iv (ivDivNat nEH_Iv.1 2)) nEH_Iv.2).2 < C3Iv.2.1 := by decide +kernel
private theorem eh_y_lt_34 : (ivDiv (ivAdd dEH_Iv (ivDivNat nEH_Iv.1 2)) nEH_Iv.2).2 < -(34 * P256) := by decide +kernel
private theorem eh_cr_nEH_nE_pos : (v2Cross nEH_Iv nEIv).1 > 0 := by decide +kernel
private theorem eh_y_gt_37 : (ivDiv (ivAdd (ivMul (ivNeg nEIv.1) dEH_Iv) (ivDivNat nEH_Iv.1 2)) (v2Cross nEH_Iv nEIv)).1 > -(37 * P256) := by decide +kernel
private theorem eh_x_lt_127 : (ivDiv (ivSub dEH_Iv (ivMul nEH_Iv.2 (-(37 * P256), -(34 * P256)))) nEH_Iv.1).2 < -(127 * P256) := by decide +kernel
private theorem eh_B_dot1 : (v2Dot (v2Sub B3Iv ehZBox) (v2Sub B1Iv B3Iv)).1 > 0 := by decide +kernel
private theorem eh_B_dot2 : (v2Dot (v2Sub B3Iv ehZBox) (v2Sub B2Iv B3Iv)).1 > 0 := by decide +kernel
private theorem eh_cr_nB_nAB : (v2Cross nBIv nABIv).1 > 0 := by decide +kernel
private theorem eh_cr_nAB_nB : (v2Cross nABIv nBIv).2 < 0 := by decide +kernel
private theorem eh_cr_nBC_nB : (v2Cross nBCIv nBIv).1 > 0 := by decide +kernel
private theorem eh_dot_nB_B1B3 : (v2Dot nBIv (v2Sub B1Iv B3Iv)).1 > 0 := by decide +kernel
private theorem eh_dot_nAB_B2B3 : (v2Dot nABIv (v2Sub B2Iv B3Iv)).2 < 0 := by decide +kernel
private theorem eh_cr_nF_nAB_neg : (v2Cross nFIv nABIv).2 < 0 := by decide +kernel
private theorem eh_cr_nFA_nF : (v2Cross nFAIv nFIv).1 > 0 := by decide +kernel
private theorem eh_cr_nEF_nF : (v2Cross nEFIv nFIv).2 < 0 := by decide +kernel
private theorem eh_dot_nAB_F2R : (v2Dot nABIv (v2Sub F2Iv RIv)).1 > 0 := by decide +kernel
private theorem eh_dot_nAB_F3R : (v2Dot nABIv (v2Sub F3Iv RIv)).2 < 0 := by decide +kernel
private theorem eh_dot_nF_F1R : (v2Dot nFIv (v2Sub F1Iv RIv)).1 > 0 := by decide +kernel
private theorem eh_d2_B3S_pos : (v2Dist2 B3Iv SIv).1 > 0 := by decide +kernel
private theorem eh_d2_B3S_lt4 : (v2Dist2 B3Iv SIv).2 < 4 * ONE := by decide +kernel
private theorem eh_S_rad_pos : (ivSub ONE_IV (ivSq (ivSub HALF_IV RIv.1))).1 > 0 := by decide +kernel

lemma inEH_linear_props {z : Plane} (hzEF : dot2 nEF_R z ≤ 1 / 2) (hzEH : z ∈ E_H) :
    1 / 2 < dot2 nEp_R z ∧ dot2 uRS_R (reflIso 0 z - R_R) < 0 := by
  have hO := one_pos_R
  have hnegEF : inVec2 (-nEF_R) negEF_Iv := ⟨inIv_neg inVec2_nEF.1, inIv_neg inVec2_nEF.2⟩
  have hdet_pos : 0 < cross2 (planeVec nEHExact) (-nEF_R) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c3_det) hO)
      (inIv_v2Cross (planeVec_inVec2 nEHExact) hnegEF).1
  have hnegEF_ge : -(1 / 2 : ℝ) ≤ dot2 (-nEF_R) z := by rw [dot2_neg_left]; linarith only [hzEF]
  have hdEH_in : inIv (planeOff nEHExact) dEH_Iv := ⟨le_refl _, le_refl _⟩
  set a3 := cross2 nEp_R (-nEF_R) / cross2 (planeVec nEHExact) (-nEF_R)
  set b3 := cross2 (planeVec nEHExact) nEp_R / cross2 (planeVec nEHExact) (-nEF_R)
  have ha3_in : inIv a3 a3_Iv := inIv_div (inIv_v2Cross inVec2_nEp hnegEF)
    (inIv_v2Cross (planeVec_inVec2 nEHExact) hnegEF) (Or.inl eh_c3_det)
  have hb3_in : inIv b3 b3_Iv := inIv_div (inIv_v2Cross (planeVec_inVec2 nEHExact) inVec2_nEp)
    (inIv_v2Cross (planeVec_inVec2 nEHExact) hnegEF) (Or.inl eh_c3_det)
  have ha3_pos : 0 < a3 := lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c3_a3) hO) ha3_in.1
  have hb3_pos : 0 < b3 := lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c3_b3) hO) hb3_in.1
  have h1_rhs : 1 / 2 < a3 * planeOff nEHExact - b3 / 2 := by
    have hin := inIv_sub (inIv_mul ha3_in hdEH_in) (inIv_divNat hb3_in (by decide : 0 < 2))
    have hR : (HALF_IV.2 : ℝ) / (ONE : ℝ) < ((ivSub (ivMul a3_Iv dEH_Iv) (ivDivNat b3_Iv 2)).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO]; exact_mod_cast eh_c3_rhs
    have hdiv2 : b3 / ((2 : Nat) : ℝ) = b3 / 2 := by norm_num
    rw [hdiv2] at hin
    linarith only [inIv_half.2, hin.1, hR]
  have hEp : 1 / 2 < dot2 nEp_R z := by
    have hdec := conic_decomp_2d (w := nEp_R) hdet_pos.ne'
    rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
    have h1 : a3 * planeOff nEHExact < a3 * dot2 (planeVec nEHExact) z := mul_lt_mul_of_pos_left hzEH ha3_pos
    have h2 : -(b3 / 2) ≤ b3 * dot2 (-nEF_R) z := by nlinarith only [hb3_pos, hnegEF_ge]
    linarith only [h1_rhs, h1, h2]
  set w4 : Plane := ⟨-uRS_R.re, uRS_R.im⟩
  have hw4_in : inVec2 w4 negRefl0RS_Iv := ⟨inIv_neg inVec2_uRS.1, inVec2_uRS.2⟩
  set a4 := cross2 w4 (-nEF_R) / cross2 (planeVec nEHExact) (-nEF_R)
  set b4 := cross2 (planeVec nEHExact) w4 / cross2 (planeVec nEHExact) (-nEF_R)
  have ha4_in : inIv a4 a4_Iv := inIv_div (inIv_v2Cross hw4_in hnegEF)
    (inIv_v2Cross (planeVec_inVec2 nEHExact) hnegEF) (Or.inl eh_c3_det)
  have hb4_in : inIv b4 b4_Iv := inIv_div (inIv_v2Cross (planeVec_inVec2 nEHExact) hw4_in)
    (inIv_v2Cross (planeVec_inVec2 nEHExact) hnegEF) (Or.inl eh_c3_det)
  have ha4_pos : 0 < a4 := lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c4_a4) hO) ha4_in.1
  have hb4_pos : 0 < b4 := lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c4_b4) hO) hb4_in.1
  have h2_rhs : 0 < (a4 * planeOff nEHExact - b4 / 2) + dot2 uRS_R R_R := by
    have hin := inIv_add (inIv_sub (inIv_mul ha4_in hdEH_in) (inIv_divNat hb4_in (by decide : 0 < 2)))
      (inIv_v2Dot inVec2_uRS inVec2_R)
    have hdiv2 : b4 / ((2 : Nat) : ℝ) = b4 / 2 := by norm_num
    rw [hdiv2] at hin
    exact lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c4_rhs) hO) hin.1
  have hRS_neg : dot2 uRS_R (reflIso 0 z - R_R) < 0 := by
    have hdot_w4 : dot2 w4 z = -dot2 uRS_R (reflIso 0 z) := by
      simp [w4, reflIso_apply, unitVec, dot2]; ring
    have hdec := conic_decomp_2d (w := w4) hdet_pos.ne'
    have hval : dot2 w4 z > a4 * planeOff nEHExact - b4 / 2 := by
      rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
      have h1 : a4 * planeOff nEHExact < a4 * dot2 (planeVec nEHExact) z := mul_lt_mul_of_pos_left hzEH ha4_pos
      have h2 : -(b4 / 2) ≤ b4 * dot2 (-nEF_R) z := by nlinarith only [hb4_pos, hnegEF_ge]
      linarith only [h1, h2]
    rw [dot2_sub_right]; linarith only [hdot_w4, hval, h2_rhs]
  exact ⟨hEp, hRS_neg⟩

lemma avoid_EH_of_hEp_le {O : Set Plane} (hOhex : O ⊆ regHex) (hEp : ∀ z ∈ O, dot2 nEp_R z ≤ 1 / 2) :
    ∀ z ∈ O, z ∉ E_H := by
  intro z hzO hzEH
  have h := (inEH_linear_props (hOhex hzO).2.2.2.1 hzEH).1
  linarith only [h, hEp z hzO]

lemma inEH_orbiform_props {O : Set Plane} (hO : IsOrbiform O) (hOS : O ⊆ slantedPal σ_rad)
    {z : Plane} (hzO : z ∈ O) (hzEH : z ∈ E_H) :
    1 / 2 < dot2 nEp_R z ∧ 1 / 2 < dot2 nE0_R z ∧ 1 < dot2 uST_R (z - S_R) := by
  have hO1 := one_pos_R
  obtain ⟨hOhex, _, hE_cut⟩ := slantedPal_iff_cuts.mp hOS
  obtain ⟨_, ⟨qB, hqBO, hqB_AB, _, hqB_B⟩, ⟨qC, hqCO, hqC_re, hqC_im⟩, _, _⟩ := orbiform_contact_points hO hOS
  have hlin := inEH_linear_props (hOhex hzO).2.2.2.1 hzEH
  have hokEH : dot2 (planeVec nEHExact) U_R ≤ planeOff nEHExact ∧
      dot2 (planeVec nEHExact) Told_R ≤ planeOff nEHExact := by
    have hU_in := inIv_v2Dot (planeVec_inVec2 nEHExact) inVec2_U
    have hT_in := inIv_v2Dot (planeVec_inVec2 nEHExact) inVec2_Told
    exact ⟨le_trans hU_in.2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast eh_okEH_U),
           le_trans hT_in.2 (by unfold planeOff; rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast eh_okEH_T)⟩
  have hz_re_ge : -(1 / 2 : ℝ) ≤ z.re := by
    have h := (hOhex hzO).2.2.2.1; unfold dot2 unitVec at h; simp at h; linarith only [h]
  have hnEH_y_neg : (planeVec nEHExact).im < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast eh_nEH_y_neg) hO1
  have hnEH_x_neg : (planeVec nEHExact).re < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast eh_nEH_x_neg) hO1
  have hz_im_lt : z.im < (planeOff nEHExact + (planeVec nEHExact).re / 2) / (planeVec nEHExact).im := by
    have h1 : planeOff nEHExact < (planeVec nEHExact).re * z.re + (planeVec nEHExact).im * z.im := hzEH
    have h2 : (planeVec nEHExact).re * z.re ≤ (planeVec nEHExact).re * (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonpos_left hz_re_ge hnEH_x_neg.le
    rw [lt_div_iff_of_neg hnEH_y_neg]; linarith only [h1, h2]
  have hdiv_in : inIv ((planeOff nEHExact + (planeVec nEHExact).re / 2) / (planeVec nEHExact).im)
      (ivDiv (ivAdd dEH_Iv (ivDivNat nEH_Iv.1 2)) nEH_Iv.2) := by
    have h := inIv_div (inIv_add (⟨le_refl _, le_refl _⟩ : inIv (planeOff nEHExact) dEH_Iv)
      (inIv_divNat (planeVec_inVec2 nEHExact).1 (by decide : 0 < 2))) (planeVec_inVec2 nEHExact).2
      (Or.inr eh_nEH_y_neg)
    simpa [nEH_Iv, show ((2 : Nat) : ℝ) = 2 by norm_num] using h
  have hz_lt_C3 : z.im < C3_R.im := by
    have hR : ((ivDiv (ivAdd dEH_Iv (ivDivNat nEH_Iv.1 2)) nEH_Iv.2).2 : ℝ) / (ONE : ℝ) < (C3Iv.2.1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast eh_y_lt_C3
    linarith only [hz_im_lt, hdiv_in.2, inVec2_C3.2.1, hR]
  have hdist_C3 : ‖z - C3_R‖ ≤ 1 := by
    have hC3_re : C3_R.re = 1 / 2 := by
      have h1 : dot2 nBC_R C3_R = 1 / 2 := (lineInterReal_eq (by
        have hn : (v2Cross nBCIv nCIv).2 < 0 := by decide +kernel
        have hR : ((v2Cross nBCIv nCIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
        linarith only [(inIv_v2Cross inVec2_nBC inVec2_nC).2, hR])).1
      simpa [dot2, nBC_R, unitVec] using h1
    have hle_sq : ‖z - C3_R‖ ^ 2 ≤ ‖z - qC‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, hC3_re, hqC_re]
      nlinarith only [hz_lt_C3, hqC_im]
    have hzqC : ‖z - qC‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 z hzO qC hqCO
    nlinarith only [hle_sq, hzqC, norm_nonneg (z - C3_R), norm_nonneg (z - qC)]
  have hU_props : dot2 nE0_R U_R = 1 / 2 ∧ ‖U_R - C3_R‖ = 1 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set uE0p : Plane := ⟨-(1 / 2), Real.sqrt 3 / 2⟩
    set p0 : Plane := (1 / 2 : ℝ) • nE0_R
    have huE0_norm : ‖uE0p‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; unfold uE0p; dsimp only; nlinarith only [hs3]
    have hperp : dot2 nE0_R uE0p = 0 := by
      unfold dot2 nE0_R uE0p unitVec
      rw [show -5 * Real.pi / 6 = -(Real.pi - Real.pi / 6) by ring, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    have hnE0_p0 : dot2 nE0_R p0 = 1 / 2 := by
      dsimp only [p0]; unfold nE0_R; rw [dot2_smul_right, dot2_self, norm_unitVec]; ring
    have hU_nE0 : dot2 nE0_R U_R = 1 / 2 := by
      unfold U_R; dsimp only; rw [dot2_add_right]
      change dot2 nE0_R p0 + dot2 nE0_R (_ • uE0p) = 1 / 2
      rw [hnE0_p0, dot2_smul_right, hperp]; ring
    have hdisc : 0 ≤ (2 * dot2 (p0 - C3_R) uE0p) ^ 2 - 4 * (dot2 (p0 - C3_R) (p0 - C3_R) - 1) := by
      have hp : (ivSub (ivSq (ivScaleInt (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (ivNeg HALF_IV, S3H_IV)) 2))
        (ivScaleInt (ivSub (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv)) ONE_IV) 4)).1 > 0 := by decide +kernel
      have hp0_in : inVec2 p0 (v2Scale HALF_IV nE0Iv) := by simpa [p0, Complex.real_smul] using inVec2_scale inIv_half inVec2_nE0
      have hu_in : inVec2 uE0p (ivNeg HALF_IV, S3H_IV) := ⟨inIv_neg inIv_half, sqrt3_half_in_S3H_IV⟩
      have h1 := inIv_sub (inIv_sq (inIv_scaleInt (inIv_v2Dot (inVec2_sub hp0_in inVec2_C3) hu_in) 2))
        (inIv_scaleInt (inIv_sub (inIv_v2Dot (inVec2_sub hp0_in inVec2_C3) (inVec2_sub hp0_in inVec2_C3)) inIv_one) 4)
      have hR : (0 : ℝ) < ((ivSub (ivSq (ivScaleInt (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (ivNeg HALF_IV, S3H_IV)) 2))
        (ivScaleInt (ivSub (v2Dot (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv) (v2Sub (v2Scale HALF_IV nE0Iv) C3Iv)) ONE_IV) 4)).1 : ℝ) / (ONE : ℝ) :=
        div_pos (by exact_mod_cast hp) hO1
      have hR' := lt_of_lt_of_le hR h1.1
      push_cast at hR'; nlinarith only [hR']
    have hU_sq : ‖U_R - C3_R‖ ^ 2 = 1 := by
      set v := p0 - C3_R
      set b := 2 * dot2 v uE0p
      set c := dot2 v v - 1
      set t := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
      have hsp : U_R - C3_R = v + t • uE0p := by unfold U_R; dsimp only [v, b, c, t, p0, uE0p]; ring
      rw [hsp, norm_add_sq_dot2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, huE0_norm, mul_one,
        dot2_smul_right, ← dot2_self]
      have hrt := Real.sq_sqrt hdisc
      have hq : t ^ 2 + b * t + c = 0 := by dsimp only [t]; nlinarith only [hrt]
      dsimp only [b, c] at hq; linarith only [hq]
    exact ⟨hU_nE0, by nlinarith only [hU_sq, norm_nonneg (U_R - C3_R)]⟩
  have hE0_gt : 1 / 2 < dot2 nE0_R z := by
    have hdet_p : 0 < cross2 (planeVec nEHExact) (C3_R - U_R) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c1_det) hO1)
        (inIv_v2Cross (planeVec_inVec2 nEHExact) (inVec2_sub inVec2_C3 inVec2_U)).1
    have hnum1 : 0 < cross2 nE0_R (C3_R - U_R) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c1_n1) hO1)
        (inIv_v2Cross inVec2_nE0 (inVec2_sub inVec2_C3 inVec2_U)).1
    have hnum2 : 0 < cross2 (planeVec nEHExact) nE0_R :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast eh_c1_n2) hO1)
        (inIv_v2Cross (planeVec_inVec2 nEHExact) inVec2_nE0).1
    have hdec := conic_decomp_2d (w := nE0_R) hdet_p.ne'
    have hzEH' : planeOff nEHExact < dot2 (planeVec nEHExact) z := hzEH
    have h1 : 0 < dot2 (planeVec nEHExact) (z - U_R) := by rw [dot2_sub_right]; linarith only [hzEH', hokEH.1]
    have h2 : 0 ≤ dot2 (C3_R - U_R) (z - U_R) := by
      have hcs := dot2_le_norm_of_unit hU_props.2 (z - C3_R)
      have hsp : z - U_R = (z - C3_R) - (U_R - C3_R) := by ring
      rw [hsp, dot2_sub_right, show C3_R - U_R = -(U_R - C3_R) by ring, dot2_neg_left, dot2_neg_left, dot2_self, hU_props.2, one_pow]
      linarith only [hcs, hdist_C3]
    have hdiff : 0 < dot2 nE0_R (z - U_R) := by
      rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
      exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hnum1 hdet_p) h1) (mul_nonneg (div_pos hnum2 hdet_p).le h2)
    rw [dot2_sub_right, hU_props.1] at hdiff; linarith only [hdiff]
  have hz_box : inVec2 z ehZBox := by
    have hz_im_hi : z.im ≤ ((-(34 * P256) : Int) : ℝ) / (ONE : ℝ) := by
      have hR : ((ivDiv (ivAdd dEH_Iv (ivDivNat nEH_Iv.1 2)) nEH_Iv.2).2 : ℝ) / (ONE : ℝ) < ((-(34 * P256) : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast eh_y_lt_34
      linarith only [hz_im_lt, hdiv_in.2, hR]
    have hnE_x_neg : nE_R.re < 0 := lt_of_le_of_lt inVec2_nE.1.2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_nE_x_neg) hO1)
    have hz_im_lo : ((-(37 * P256) : Int) : ℝ) / (ONE : ℝ) ≤ z.im := by
      have hcr_pos : 0 < cross2 (planeVec nEHExact) nE_R :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast eh_cr_nEH_nE_pos) hO1) (inIv_v2Cross (planeVec_inVec2 nEHExact) inVec2_nE).1
      have h1 : nE_R.re * z.re + nE_R.im * z.im ≤ 1 / 2 := hE_cut z hzO
      have h2 : planeOff nEHExact < (planeVec nEHExact).re * z.re + (planeVec nEHExact).im * z.im := hzEH
      have hnum_lt : (-nE_R.re) * planeOff nEHExact + (planeVec nEHExact).re / 2 < cross2 (planeVec nEHExact) nE_R * z.im := by
        unfold cross2
        have ha : (-nE_R.re) * planeOff nEHExact < (-nE_R.re) * ((planeVec nEHExact).re * z.re + (planeVec nEHExact).im * z.im) :=
          mul_lt_mul_of_pos_left h2 (by linarith only [hnE_x_neg])
        have hb : (planeVec nEHExact).re * (1 / 2) ≤ (planeVec nEHExact).re * (nE_R.re * z.re + nE_R.im * z.im) :=
          mul_le_mul_of_nonpos_left h1 hnEH_x_neg.le
        linarith only [ha, hb]
      have h3 : ((-nE_R.re) * planeOff nEHExact + (planeVec nEHExact).re / 2) / cross2 (planeVec nEHExact) nE_R < z.im := by
        rw [div_lt_iff₀ hcr_pos]; linarith only [hnum_lt]
      have h4 := inIv_div (inIv_add (inIv_mul (inIv_neg inVec2_nE.1) (⟨le_refl _, le_refl _⟩ : inIv (planeOff nEHExact) dEH_Iv))
          (inIv_divNat (planeVec_inVec2 nEHExact).1 (by decide : 0 < 2)))
        (inIv_v2Cross (planeVec_inVec2 nEHExact) inVec2_nE) (Or.inl eh_cr_nEH_nE_pos)
      have hdiv2 : (planeVec nEHExact).re / ((2 : Nat) : ℝ) = (planeVec nEHExact).re / 2 := by norm_num
      rw [hdiv2] at h4
      have hR : ((-(37 * P256) : Int) : ℝ) / (ONE : ℝ) <
          ((ivDiv (ivAdd (ivMul (ivNeg nEIv.1) dEH_Iv) (ivDivNat nEH_Iv.1 2)) (v2Cross nEH_Iv nEIv)).1 : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast eh_y_gt_37
      have h4' : inIv (((-nE_R.re) * planeOff nEHExact + (planeVec nEHExact).re / 2) / cross2 (planeVec nEHExact) nE_R)
          (ivDiv (ivAdd (ivMul (ivNeg nEIv.1) dEH_Iv) (ivDivNat nEH_Iv.1 2)) (v2Cross nEH_Iv nEIv)) := by
        simpa [nEH_Iv] using h4
      linarith only [h3, h4'.1, hR]
    have hz_re_hi : z.re ≤ ((-(127 * P256) : Int) : ℝ) / (ONE : ℝ) := by
      have hy_in : inIv z.im (-(37 * P256), -(34 * P256)) := ⟨hz_im_lo, hz_im_hi⟩
      have h1 : z.re < (planeOff nEHExact - (planeVec nEHExact).im * z.im) / (planeVec nEHExact).re := by
        rw [lt_div_iff_of_neg hnEH_x_neg]; have h2 : planeOff nEHExact < (planeVec nEHExact).re * z.re + (planeVec nEHExact).im * z.im := hzEH; linarith only [h2]
      have h2 := inIv_div (inIv_sub (⟨le_refl _, le_refl _⟩ : inIv (planeOff nEHExact) dEH_Iv)
        (inIv_mul (planeVec_inVec2 nEHExact).2 hy_in)) (planeVec_inVec2 nEHExact).1
        (Or.inr eh_nEH_x_neg)
      have h2' : inIv ((planeOff nEHExact - (planeVec nEHExact).im * z.im) / (planeVec nEHExact).re)
          (ivDiv (ivSub dEH_Iv (ivMul nEH_Iv.2 (-(37 * P256), -(34 * P256)))) nEH_Iv.1) := by
        simpa [nEH_Iv] using h2
      have hR : ((ivDiv (ivSub dEH_Iv (ivMul nEH_Iv.2 (-(37 * P256), -(34 * P256)))) nEH_Iv.1).2 : ℝ) / (ONE : ℝ) <
          ((-(127 * P256) : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast eh_x_lt_127
      linarith only [h1, h2'.2, hR]
    unfold ehZBox
    exact ⟨⟨by linarith only [hz_re_ge, inIv_half.2, (show ((-HALF_IV.2 : Int) : ℝ) / (ONE : ℝ) = -((HALF_IV.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)], hz_re_hi⟩,
           ⟨hz_im_lo, hz_im_hi⟩⟩
  have hdist_B3 : ‖z - B3_R‖ ≤ 1 := by
    have hB_g : cross2 nB_R nAB_R ≠ 0 ∧ dot2 nB_R B3_R = 1 / 2 ∧ dot2 nAB_R B3_R = 1 / 2 ∧
        dot2 nAB_R B1_R = 1 / 2 ∧ dot2 nB_R B2_R = 1 / 2 ∧
        0 < dot2 nB_R (B1_R - B3_R) ∧ dot2 nAB_R (B2_R - B3_R) < 0 := by
      have h1 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_lt (lt_of_le_of_lt (inIv_v2Cross inVec2_nAB inVec2_nB).2
        (div_neg_of_neg_of_pos (by exact_mod_cast eh_cr_nAB_nB) hO1)))
      have h2 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast eh_cr_nBC_nB) hO1)
        (inIv_v2Cross inVec2_nBC inVec2_nB).1))
      exact ⟨ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast eh_cr_nB_nAB) hO1) (inIv_v2Cross inVec2_nB inVec2_nAB).1),
        h1.2, h1.1, F1_B1_on_hex.2.2.1, h2.2,
        lt_of_lt_of_le (div_pos (by exact_mod_cast eh_dot_nB_B1B3) hO1) (inIv_v2Dot inVec2_nB (inVec2_sub inVec2_B1 inVec2_B3)).1,
        lt_of_le_of_lt (inIv_v2Dot inVec2_nAB (inVec2_sub inVec2_B2 inVec2_B3)).2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_dot_nAB_B2B3) hO1)⟩
    have hw1 : 0 < dot2 (B3_R - z) (B1_R - B3_R) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast eh_B_dot1) hO1)
        (inIv_v2Dot (inVec2_sub inVec2_B3 hz_box) (inVec2_sub inVec2_B1 inVec2_B3)).1
    have hw2 : 0 < dot2 (B3_R - z) (B2_R - B3_R) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast eh_B_dot2) hO1)
        (inIv_v2Dot (inVec2_sub inVec2_B3 hz_box) (inVec2_sub inVec2_B2 inVec2_B3)).1
    have hle := tri_cone_dot_le hB_g.1 hB_g.2.1 hB_g.2.2.1 hB_g.2.2.2.1 hB_g.2.2.2.2.1
      hB_g.2.2.2.2.2.1 hB_g.2.2.2.2.2.2 hqB_B hqB_AB (w := z - B3_R)
      (by rw [show z - B3_R = -(B3_R - z) by ring, dot2_neg_left]; linarith only [hw1])
      (by rw [show z - B3_R = -(B3_R - z) by ring, dot2_neg_left]; linarith only [hw2])
    have hdot_nn : 0 ≤ dot2 (B3_R - z) (qB - B3_R) := by
      rw [show B3_R - z = -(z - B3_R) by ring, dot2_neg_left, dot2_sub_right]; linarith only [hle]
    have hsq : ‖z - B3_R‖ ^ 2 ≤ ‖z - qB‖ ^ 2 := by
      have hsp : qB - z = (B3_R - z) + (qB - B3_R) := by ring
      rw [show ‖z - qB‖ = ‖qB - z‖ from norm_sub_rev _ _, show ‖z - B3_R‖ = ‖B3_R - z‖ from norm_sub_rev _ _,
        hsp, norm_add_sq_dot2]
      nlinarith only [hdot_nn, sq_nonneg ‖qB - B3_R‖]
    have hzqB : ‖z - qB‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 z hzO qB hqBO
    nlinarith only [hsq, hzqB, norm_nonneg (z - B3_R), norm_nonneg (z - qB)]
  have hTold_norms : ‖Told_R - S_R‖ = 1 ∧ ‖Told_R - B3_R‖ = 1 := by
    have hd2_p : 0 < ‖B3_R - S_R‖ ^ 2 :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast eh_d2_B3S_pos) hO1) (inIv_v2Dist2 inVec2_B3 inVec2_S).1
    have hd2_le : ‖B3_R - S_R‖ ^ 2 ≤ 4 := by
      have hR : ((v2Dist2 B3Iv SIv).2 : ℝ) / (ONE : ℝ) < ((4 * ONE : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast eh_d2_B3S_lt4
      have h4 : ((4 * ONE : Int) : ℝ) / (ONE : ℝ) = 4 := by push_cast; field_simp [hO1.ne']
      linarith only [(inIv_v2Dist2 inVec2_B3 inVec2_S).2, hR, h4]
    have hcc := circleCircleReal_dist_and_branch (c1 := S_R) (c2 := B3_R) (flipSign := false) hd2_p hd2_le
    exact ⟨hcc.1, hcc.2.1⟩
  have huST_gt : 1 < dot2 uST_R (z - S_R) := by
    have hdet_n : cross2 (planeVec nEHExact) (B3_R - Told_R) < 0 :=
      lt_of_le_of_lt (inIv_v2Cross (planeVec_inVec2 nEHExact) (inVec2_sub inVec2_B3 inVec2_Told)).2
        (div_neg_of_neg_of_pos (by exact_mod_cast eh_c2_det) hO1)
    have hnum1 : cross2 uST_R (B3_R - Told_R) < 0 :=
      lt_of_le_of_lt (inIv_v2Cross inVec2_uST (inVec2_sub inVec2_B3 inVec2_Told)).2
        (div_neg_of_neg_of_pos (by exact_mod_cast eh_c2_n1) hO1)
    have hnum2 : cross2 (planeVec nEHExact) uST_R < 0 :=
      lt_of_le_of_lt (inIv_v2Cross (planeVec_inVec2 nEHExact) inVec2_uST).2
        (div_neg_of_neg_of_pos (by exact_mod_cast eh_c2_n2) hO1)
    have hdec := conic_decomp_2d (w := uST_R) hdet_n.ne
    have hzEH' : planeOff nEHExact < dot2 (planeVec nEHExact) z := hzEH
    have h1 : 0 < dot2 (planeVec nEHExact) (z - Told_R) := by rw [dot2_sub_right]; linarith only [hzEH', hokEH.2]
    have h2 : 0 ≤ dot2 (B3_R - Told_R) (z - Told_R) := by
      have hcs := dot2_le_norm_of_unit hTold_norms.2 (z - B3_R)
      have hsp : z - Told_R = (z - B3_R) - (Told_R - B3_R) := by ring
      rw [hsp, dot2_sub_right, show B3_R - Told_R = -(Told_R - B3_R) by ring, dot2_neg_left, dot2_neg_left, dot2_self, hTold_norms.2, one_pow]
      linarith only [hcs, hdist_B3]
    have hdiff : 0 < dot2 uST_R (z - Told_R) := by
      rw [hdec, dot2_add_left, dot2_smul_left, dot2_smul_left]
      exact add_pos_of_pos_of_nonneg (mul_pos (div_pos_of_neg_of_neg hnum1 hdet_n) h1) (mul_nonneg (div_pos_of_neg_of_neg hnum2 hdet_n).le h2)
    have hsp : z - S_R = (z - Told_R) + uST_R := by unfold uST_R; ring
    rw [hsp, dot2_add_right, dot2_self, show ‖uST_R‖ = 1 from hTold_norms.1, one_pow]
    linarith only [hdiff]
  exact ⟨hlin.1, hE0_gt, huST_gt⟩

lemma enter_EH_uRS_pos {O : Set Plane} (hO : IsOrbiform O) (hOS : O ⊆ slantedPal σ_rad)
    (hEH : ∃ z ∈ O, z ∈ E_H) : ∀ p ∈ O, 0 < dot2 uRS_R (p - R_R) := by
  have hO1 := one_pos_R
  obtain ⟨z0, hz0O, hz0EH⟩ := hEH
  obtain ⟨_, _, hz0_uST⟩ := inEH_orbiform_props hO hOS hz0O hz0EH
  obtain ⟨_, _, ⟨qC, hqCO, hqC_re, _⟩, _, _⟩ := orbiform_contact_points hO hOS
  have huST_im : uST_R.im < 0 := lt_of_le_of_lt inVec2_uST.2.2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_uST_im) hO1)
  have huRS_im : uRS_R.im < 0 := lt_of_le_of_lt inVec2_uRS.2.2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_uRS_im) hO1)
  have huST_norm : ‖uST_R‖ = 1 := by
    have hd2_p : 0 < ‖B3_R - S_R‖ ^ 2 := lt_of_lt_of_le (div_pos (by exact_mod_cast eh_d2_B3S_pos) hO1) (inIv_v2Dist2 inVec2_B3 inVec2_S).1
    have hd2_le : ‖B3_R - S_R‖ ^ 2 ≤ 4 := by
      have hR : ((v2Dist2 B3Iv SIv).2 : ℝ) / (ONE : ℝ) < ((4 * ONE : Int) : ℝ) / (ONE : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast eh_d2_B3S_lt4
      have h4 : ((4 * ONE : Int) : ℝ) / (ONE : ℝ) = 4 := by push_cast; field_simp [hO1.ne']
      linarith only [(inIv_v2Dist2 inVec2_B3 inVec2_S).2, hR, h4]
    exact (circleCircleReal_dist_and_branch (c1 := S_R) (c2 := B3_R) (flipSign := false) hd2_p hd2_le).1
  have hS_re : S_R.re = 1 / 2 := rfl
  have hqC_lt : qC.im < S_R.im := by
    by_contra hge; push Not at hge
    have hdot : 1 < dot2 uST_R (z0 - qC) := by
      have hsp : dot2 uST_R (z0 - qC) = dot2 uST_R (z0 - S_R) + uST_R.im * (S_R.im - qC.im) := by
        unfold dot2; simp only [Complex.sub_re, Complex.sub_im, hqC_re, hS_re]; ring
      nlinarith only [hsp, hz0_uST, huST_im, hge]
    have hdist : ‖z0 - qC‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 z0 hz0O qC hqCO
    linarith only [hdot, dot2_le_norm_of_unit huST_norm (z0 - qC), hdist]
  have huRS_norm : ‖uRS_R‖ = 1 := by
    have hrad_nn : 0 ≤ 1 - (1 / 2 - R_R.re) ^ 2 := by
      have h1 := inIv_sub inIv_one (inIv_sq (inIv_sub inIv_half inVec2_R.1))
      exact le_trans (div_pos (by exact_mod_cast eh_S_rad_pos) hO1).le h1.1
    have hsq : ‖uRS_R‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; unfold uRS_R S_R
      simp only [Complex.sub_re, Complex.sub_im]
      have hrt := Real.sq_sqrt hrad_nn
      nlinarith only [hrt]
    nlinarith only [hsq, norm_nonneg uRS_R]
  intro p hpO
  have hdist : ‖qC - p‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 qC hqCO p hpO
  have hcs := dot2_le_norm_of_unit huRS_norm (qC - p)
  have hsp : dot2 uRS_R (qC - p) = 1 - dot2 uRS_R (p - R_R) + uRS_R.im * (qC.im - S_R.im) := by
    have h1 : dot2 uRS_R (S_R - R_R) = 1 := by unfold uRS_R; rw [dot2_self, show ‖S_R - R_R‖ = 1 from huRS_norm, one_pow]
    have h2 : dot2 uRS_R (qC - S_R) = uRS_R.im * (qC.im - S_R.im) := by unfold dot2; simp [hqC_re, hS_re]
    have h3 : qC - p = (qC - S_R) + (S_R - R_R) - (p - R_R) := by ring
    rw [h3, dot2_sub_right, dot2_add_right, h1, h2]; ring
  nlinarith only [hdist, hcs, hsp, huRS_im, hqC_lt]

theorem prop10_avoid_EH {O : Set Plane} (hO : IsOrbiform O) (hOS : O ⊆ slantedPal σ_rad) :
    ∃ g : Plane ≃ᵢ Plane, g '' O ⊆ slantedPal σ_rad ∧ ∀ z ∈ g '' O, z ∉ E_H := by
  by_cases hEH : ∃ z ∈ O, z ∈ E_H
  · have hO1 := one_pos_R
    obtain ⟨hOhex, hC_cut, _⟩ := slantedPal_iff_cuts.mp hOS
    obtain ⟨z0, hz0O, hz0EH⟩ := hEH
    obtain ⟨hz0_Ep, hz0_E0, _⟩ := inEH_orbiform_props hO hOS hz0O hz0EH
    have huRS_O : ∀ p ∈ O, 0 < dot2 uRS_R (p - R_R) := enter_EH_uRS_pos hO hOS ⟨z0, hz0O, hz0EH⟩
    have hBp_lt : supportFn O (unitVec (degToRad 142253 5000)) < 1 / 2 := by
      have hneg : unitVec (degToRad 142253 5000) = -nEp_R := by
        unfold nEp_R; rw [show degToRad 142253 5000 = degToRad (-757747) 5000 + Real.pi by unfold degToRad; ring, unitVec_add_pi]
      have hcw : supportFn O nEp_R + supportFn O (-nEp_R) = 1 := hO.constant_width (norm_unitVec (degToRad (-757747) 5000))
      have hgt : 1 / 2 < supportFn O nEp_R := lt_of_lt_of_le hz0_Ep (hO.dot2_le_supportFn _ hz0O)
      rw [hneg]; linarith only [hcw, hgt]
    by_cases hFp : supportFn O nFp_R ≤ 1 / 2
    ·
      refine ⟨reflIso 0, ?_, ?_⟩
      · rw [slantedPal_iff_cuts]
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨p, hp, rfl⟩
          simpa using reflIso_regHex_pres 0 (hOhex hp)
        · rintro _ ⟨p, hp, rfl⟩
          unfold nC_R; rw [dot2_unitVec_reflIso]
          rw [show 2 * (0 : ℝ) - degToRad (-142253) 5000 = degToRad 142253 5000 by unfold degToRad; ring]
          exact le_trans (hO.dot2_le_supportFn _ hp) hBp_lt.le
        · rintro _ ⟨p, hp, rfl⟩
          unfold nE_R; rw [dot2_unitVec_reflIso]
          rw [show 2 * (0 : ℝ) - degToRad (-742253) 5000 = degToRad 742253 5000 by unfold degToRad; ring]
          exact le_trans (hO.dot2_le_supportFn _ hp) hFp
      · rintro _ ⟨p, hp, rfl⟩ hwEH
        have hwHex : reflIso 0 p ∈ regHex := by simpa using reflIso_regHex_pres 0 (hOhex hp)
        have hneg := (inEH_linear_props hwHex.2.2.2.1 hwEH).2
        rw [reflIso_invol] at hneg
        linarith only [hneg, huRS_O p hp]
    · push Not at hFp
      by_cases hAp : supportFn O (unitVec (degToRad 442253 5000)) ≤ 1 / 2
      ·
        have hg_sub : reflIso (-Real.pi / 6) '' O ⊆ slantedPal σ_rad := by
          rw [slantedPal_iff_cuts]
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨p, hp, rfl⟩
            have h := reflIso_regHex_pres (-1) (hOhex hp)
            rwa [show ((-1 : ℤ) : ℝ) * (Real.pi / 6) = -Real.pi / 6 by push_cast; ring] at h
          · rintro _ ⟨p, hp, rfl⟩
            unfold nC_R; rw [dot2_unitVec_reflIso]
            have hneg : unitVec (2 * (-Real.pi / 6) - degToRad (-142253) 5000) = -nFp_R := by
              unfold nFp_R; rw [← unitVec_add_pi (degToRad 742253 5000)]
              exact unitVec_eq_of_sub_int_mul_two_pi (-1) (by unfold degToRad; push_cast; ring)
            rw [hneg]
            have hcw : supportFn O nFp_R + supportFn O (-nFp_R) = 1 := hO.constant_width (norm_unitVec (degToRad 742253 5000))
            have hle : supportFn O (-nFp_R) < 1 / 2 := by linarith only [hcw, hFp]
            exact le_trans (hO.dot2_le_supportFn _ hp) hle.le
          · rintro _ ⟨p, hp, rfl⟩
            unfold nE_R; rw [dot2_unitVec_reflIso]
            rw [show 2 * (-Real.pi / 6) - degToRad (-742253) 5000 = degToRad 442253 5000 by unfold degToRad; ring]
            exact le_trans (hO.dot2_le_supportFn _ hp) hAp
        refine ⟨reflIso (-Real.pi / 6), hg_sub, ?_⟩
        by_contra hbad; push Not at hbad
        have huRS_g : ∀ p ∈ O, 0 < dot2 uRS_R (reflIso (-Real.pi / 6) p - R_R) := fun p hp =>
          enter_EH_uRS_pos (hO.image_isometry (reflIso (-Real.pi / 6))) hg_sub hbad _ ⟨p, hp, rfl⟩
        obtain ⟨⟨pF, hpFO, hpF_EF, hpF_FA, hpF_F⟩, _, _, _, _⟩ := orbiform_contact_points hO hOS
        have hdet_FA : cross2 nF_R nAB_R ≠ 0 := ne_of_lt (lt_of_le_of_lt
          (inIv_v2Cross inVec2_nF inVec2_nAB).2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_cr_nF_nAB_neg) hO1))
        have hR_eq : dot2 nF_R R_R = 1 / 2 ∧ dot2 nAB_R R_R = 0 := lineInterReal_eq hdet_FA
        have hF2_eq : dot2 nFA_R F2_R = 1 / 2 ∧ dot2 nF_R F2_R = 1 / 2 := lineInterReal_eq (ne_of_gt
          (lt_of_lt_of_le (div_pos (by exact_mod_cast eh_cr_nFA_nF) hO1) (inIv_v2Cross inVec2_nFA inVec2_nF).1))
        have hF3_eq : dot2 nEF_R F3_R = 1 / 2 ∧ dot2 nF_R F3_R = 1 / 2 := lineInterReal_eq (ne_of_lt
          (lt_of_le_of_lt (inIv_v2Cross inVec2_nEF inVec2_nF).2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_cr_nEF_nF) hO1)))
        have hF1_AB : dot2 nAB_R F1_R = 0 := by
          unfold dot2 nAB_R F1_R unitVec; rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
          have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]; ring
        have hF1_F : 0 < dot2 nF_R (F1_R - R_R) := lt_of_lt_of_le
          (div_pos (by exact_mod_cast eh_dot_nF_F1R) hO1) (inIv_v2Dot inVec2_nF (inVec2_sub inVec2_F1 inVec2_R)).1
        have hF2_AB : 0 < dot2 nAB_R (F2_R - R_R) := lt_of_lt_of_le
          (div_pos (by exact_mod_cast eh_dot_nAB_F2R) hO1) (inIv_v2Dot inVec2_nAB (inVec2_sub inVec2_F2 inVec2_R)).1
        have hF3_AB : dot2 nAB_R (F3_R - R_R) < 0 := lt_of_le_of_lt
          (inIv_v2Dot inVec2_nAB (inVec2_sub inVec2_F3 inVec2_R)).2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_dot_nAB_F3R) hO1)
        have huRS_F1 : dot2 uRS_R (F1_R - R_R) < 0 := lt_of_le_of_lt
          (inIv_v2Dot inVec2_uRS (inVec2_sub inVec2_F1 inVec2_R)).2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_uRS_F1) hO1)
        have huRS_F3 : dot2 uRS_R (F3_R - R_R) < 0 := lt_of_le_of_lt
          (inIv_v2Dot inVec2_uRS (inVec2_sub inVec2_F3 inVec2_R)).2 (div_neg_of_neg_of_pos (by exact_mod_cast eh_uRS_F3) hO1)
        have hrefl_cf_eq : ∀ q : Plane, reflIso (-Real.pi / 6) q =
            ⟨q.re / 2 - (Real.sqrt 3 / 2) * q.im, -(Real.sqrt 3 / 2) * q.re - q.im / 2⟩ := by
          intro q
          have hc' : Real.cos (2 * (-Real.pi / 6)) = 1 / 2 := by rw [show 2 * (-Real.pi / 6) = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
          have hs' : Real.sin (2 * (-Real.pi / 6)) = -(Real.sqrt 3 / 2) := by rw [show 2 * (-Real.pi / 6) = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
          apply Complex.ext <;> (simp only [reflIso_apply, unitVec, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hc', hs']; ring)
        have hrefl_R : reflIso (-Real.pi / 6) R_R = R_R := by
          have h1 : dot2 nAB_R R_R = 0 := hR_eq.2
          unfold dot2 nAB_R unitVec at h1; rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          rw [hrefl_cf_eq]; apply Complex.ext <;> dsimp only
          · linear_combination -h1
          · linear_combination -(Real.sqrt 3) * h1 + (R_R.im / 2) * hs3
        have hrefl_F1 : reflIso (-Real.pi / 6) F1_R = F1_R := by
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          rw [hrefl_cf_eq]; unfold F1_R; apply Complex.ext <;> dsimp only <;> (field_simp [hs3ne]; nlinarith only [hs3])
        have hrefl_F2_neg : dot2 uRS_R (reflIso (-Real.pi / 6) F2_R - R_R) < 0 := by
          have hrF2_in : inVec2 (reflIso (-Real.pi / 6) F2_R)
              (ivSub (ivDivNat F2Iv.1 2) (ivMulPos F2Iv.2 S3H_IV),
               ivSub (ivNeg (ivMulPos F2Iv.1 S3H_IV)) (ivDivNat F2Iv.2 2)) := by
            rw [hrefl_cf_eq]
            have h1 := inIv_divNat inVec2_F2.1 (by decide : 0 < 2)
            have h2 := inIv_mulPos inVec2_F2.2 sqrt3_half_in_S3H_IV (by decide)
            have h3 := inIv_mulPos inVec2_F2.1 sqrt3_half_in_S3H_IV (by decide)
            have h4 := inIv_divNat inVec2_F2.2 (by decide : 0 < 2)
            rw [mul_comm] at h2 h3
            refine ⟨by simpa [show ((2 : Nat) : ℝ) = 2 by norm_num] using inIv_sub h1 h2,
              by simpa [show ((2 : Nat) : ℝ) = 2 by norm_num, neg_mul] using inIv_sub (inIv_neg h3) h4⟩
          exact lt_of_le_of_lt (inIv_v2Dot inVec2_uRS (inVec2_sub hrF2_in inVec2_R)).2
            (div_neg_of_neg_of_pos (by exact_mod_cast eh_uRS_rF2) hO1)
        rcases le_total (dot2 nAB_R pF) 0 with hle0 | hge0
        ·
          set α := dot2 nF_R (pF - R_R) / dot2 nF_R (F1_R - R_R)
          set β := dot2 nAB_R (pF - R_R) / dot2 nAB_R (F3_R - R_R)
          have hα0 : 0 ≤ α := div_nonneg (by rw [dot2_sub_right, hR_eq.1]; linarith only [hpF_F]) hF1_F.le
          have hβ0 : 0 ≤ β := div_nonneg_of_nonpos (by rw [dot2_sub_right, hR_eq.2]; linarith only [hle0]) hF3_AB.le
          have hbas : pF - R_R = α • (F1_R - R_R) + β • (F3_R - R_R) := by
            have hd1 : dot2 nF_R (pF - R_R) = dot2 nF_R (α • (F1_R - R_R) + β • (F3_R - R_R)) := by
              rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
                show dot2 nF_R (F3_R - R_R) = 0 by rw [dot2_sub_right, hF3_eq.2, hR_eq.1, sub_self],
                mul_zero, add_zero, div_mul_cancel₀ _ hF1_F.ne']
            have hd2 : dot2 nAB_R (pF - R_R) = dot2 nAB_R (α • (F1_R - R_R) + β • (F3_R - R_R)) := by
              rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
                show dot2 nAB_R (F1_R - R_R) = 0 by rw [dot2_sub_right, hF1_AB, hR_eq.2, sub_self],
                mul_zero, zero_add, div_mul_cancel₀ _ hF3_AB.ne]
            set d := (pF - R_R) - (α • (F1_R - R_R) + β • (F3_R - R_R))
            have hz1 : dot2 nF_R d = 0 := by rw [dot2_sub_right, hd1, sub_self]
            have hz2 : dot2 nAB_R d = 0 := by rw [dot2_sub_right, hd2, sub_self]
            unfold dot2 at hz1 hz2
            have hdx : cross2 nF_R nAB_R * d.re = 0 := by unfold cross2; linear_combination nAB_R.im * hz1 - nF_R.im * hz2
            have hdy : cross2 nF_R nAB_R * d.im = 0 := by unfold cross2; linear_combination -nAB_R.re * hz1 + nF_R.re * hz2
            have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet_FA) ((mul_eq_zero.mp hdy).resolve_left hdet_FA)
            linear_combination hd0
          have hle_rs : dot2 uRS_R (pF - R_R) ≤ 0 := by
            rw [hbas, dot2_add_right, dot2_smul_right, dot2_smul_right]
            linarith only [mul_nonpos_of_nonneg_of_nonpos hα0 huRS_F1.le, mul_nonpos_of_nonneg_of_nonpos hβ0 huRS_F3.le]
          linarith only [hle_rs, huRS_O pF hpFO]
        ·
          set α := dot2 nF_R (pF - R_R) / dot2 nF_R (F1_R - R_R)
          set β := dot2 nAB_R (pF - R_R) / dot2 nAB_R (F2_R - R_R)
          have hα0 : 0 ≤ α := div_nonneg (by rw [dot2_sub_right, hR_eq.1]; linarith only [hpF_F]) hF1_F.le
          have hβ0 : 0 ≤ β := div_nonneg (by rw [dot2_sub_right, hR_eq.2]; linarith only [hge0]) hF2_AB.le
          have hbas : pF - R_R = α • (F1_R - R_R) + β • (F2_R - R_R) := by
            have hd1 : dot2 nF_R (pF - R_R) = dot2 nF_R (α • (F1_R - R_R) + β • (F2_R - R_R)) := by
              rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
                show dot2 nF_R (F2_R - R_R) = 0 by rw [dot2_sub_right, hF2_eq.2, hR_eq.1, sub_self],
                mul_zero, add_zero, div_mul_cancel₀ _ hF1_F.ne']
            have hd2 : dot2 nAB_R (pF - R_R) = dot2 nAB_R (α • (F1_R - R_R) + β • (F2_R - R_R)) := by
              rw [dot2_add_right, dot2_smul_right, dot2_smul_right,
                show dot2 nAB_R (F1_R - R_R) = 0 by rw [dot2_sub_right, hF1_AB, hR_eq.2, sub_self],
                mul_zero, zero_add, div_mul_cancel₀ _ hF2_AB.ne']
            set d := (pF - R_R) - (α • (F1_R - R_R) + β • (F2_R - R_R))
            have hz1 : dot2 nF_R d = 0 := by rw [dot2_sub_right, hd1, sub_self]
            have hz2 : dot2 nAB_R d = 0 := by rw [dot2_sub_right, hd2, sub_self]
            unfold dot2 at hz1 hz2
            have hdx : cross2 nF_R nAB_R * d.re = 0 := by unfold cross2; linear_combination nAB_R.im * hz1 - nF_R.im * hz2
            have hdy : cross2 nF_R nAB_R * d.im = 0 := by unfold cross2; linear_combination -nAB_R.re * hz1 + nF_R.re * hz2
            have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet_FA) ((mul_eq_zero.mp hdy).resolve_left hdet_FA)
            linear_combination hd0
          have hlin_cf : reflIso (-Real.pi / 6) pF - R_R =
              α • (F1_R - R_R) + β • (reflIso (-Real.pi / 6) F2_R - R_R) := by
            have h1 : pF = R_R + α • (F1_R - R_R) + β • (F2_R - R_R) := by linear_combination hbas
            have hadd : ∀ a b : Plane, reflIso (-Real.pi / 6) (a + b) = reflIso (-Real.pi / 6) a + reflIso (-Real.pi / 6) b :=
              fun a b => by simp [reflIso_apply, map_add, mul_add]
            have hsub : ∀ a b : Plane, reflIso (-Real.pi / 6) (a - b) = reflIso (-Real.pi / 6) a - reflIso (-Real.pi / 6) b :=
              fun a b => by simp [reflIso_apply, map_sub, mul_sub]
            have hsm : ∀ (c : ℝ) (a : Plane), reflIso (-Real.pi / 6) (c • a) = c • reflIso (-Real.pi / 6) a :=
              fun c a => by simp [reflIso_apply, Complex.real_smul]; ring
            rw [h1, hadd, hadd, hsm, hsm, hsub, hsub, hrefl_R, hrefl_F1]; ring
          have hle_rs : dot2 uRS_R (reflIso (-Real.pi / 6) pF - R_R) ≤ 0 := by
            rw [hlin_cf, dot2_add_right, dot2_smul_right, dot2_smul_right]
            linarith only [mul_nonpos_of_nonneg_of_nonpos hα0 huRS_F1.le, mul_nonpos_of_nonneg_of_nonpos hβ0 hrefl_F2_neg.le]
          linarith only [hle_rs, huRS_g pF hpFO]
      ·
        push Not at hAp
        have hg_sub : reflIso (2 * Real.pi / 3) '' O ⊆ slantedPal σ_rad := by
          rw [slantedPal_iff_cuts]
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨p, hp, rfl⟩
            have h := reflIso_regHex_pres 4 (hOhex hp)
            rwa [show ((4 : ℤ) : ℝ) * (Real.pi / 6) = 2 * Real.pi / 3 by push_cast; ring] at h
          · rintro _ ⟨p, hp, rfl⟩
            unfold nC_R; rw [dot2_unitVec_reflIso]
            have hneg : unitVec (2 * (2 * Real.pi / 3) - degToRad (-142253) 5000) = -unitVec (degToRad 442253 5000) := by
              rw [show 2 * (2 * Real.pi / 3) - degToRad (-142253) 5000 = degToRad 442253 5000 + Real.pi by unfold degToRad; ring]
              exact unitVec_add_pi _
            rw [hneg]
            have hcw := hO.constant_width (norm_unitVec (degToRad 442253 5000))
            have hle : supportFn O (-unitVec (degToRad 442253 5000)) < 1 / 2 := by linarith only [hcw, hAp]
            exact le_trans (hO.dot2_le_supportFn _ hp) hle.le
          · rintro _ ⟨p, hp, rfl⟩
            unfold nE_R; rw [dot2_unitVec_reflIso]
            rw [unitVec_eq_of_sub_int_mul_two_pi 1 (by unfold degToRad; push_cast; ring : 2 * (2 * Real.pi / 3) - degToRad (-742253) 5000 - degToRad 142253 5000 = (1 : ℤ) * (2 * Real.pi))]
            exact le_trans (hO.dot2_le_supportFn _ hp) hBp_lt.le
        refine ⟨reflIso (2 * Real.pi / 3), hg_sub, ?_⟩
        rintro _ ⟨p, hp, rfl⟩ hwEH
        have hwE0 := (inEH_orbiform_props (hO.image_isometry (reflIso (2 * Real.pi / 3))) hg_sub ⟨p, hp, rfl⟩ hwEH).2.1
        have hneg_E0 : dot2 nE0_R (reflIso (2 * Real.pi / 3) p) = -dot2 nE0_R p := by
          unfold nE0_R; rw [dot2_unitVec_reflIso]
          have h1 : unitVec (2 * (2 * Real.pi / 3) - (-5 * Real.pi / 6)) = -unitVec (-5 * Real.pi / 6) := by
            rw [← unitVec_add_pi (-5 * Real.pi / 6)]
            exact unitVec_eq_of_sub_int_mul_two_pi 1 (by push_cast; ring)
          rw [h1, dot2_neg_left]
        have hdot : 1 < dot2 nE0_R (z0 - p) := by rw [dot2_sub_right]; linarith only [hz0_E0, hwE0, hneg_E0]
        have hdist : ‖z0 - p‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 z0 hz0O p hp
        have hcs : dot2 nE0_R (z0 - p) ≤ ‖z0 - p‖ := dot2_le_norm_of_unit (norm_unitVec (-5 * Real.pi / 6)) (z0 - p)
        linarith only [hdot, hcs, hdist]
  · push Not at hEH
    exact ⟨IsometryEquiv.refl Plane, by rintro _ ⟨p, hp, rfl⟩; exact hOS hp, by rintro _ ⟨p, hp, rfl⟩; exact hEH p hp⟩


def inAHstar_pt (z : Plane) : Prop :=
  ∃ s ∈ Icc (-th_R) th_R, ∃ t ∈ Icc (-tau_R) tau_R, z = X_real s t ∧ inAHstar_st s t

private def uBoxIv : Vec2Iv := ((-HALF_IV.2, HALF_IV.2), (115 * P256, 154 * P256))
private def xPt_c8 : Vec2Iv × Bool := X_iv thIv (25 * P256, 25 * P256)

private theorem uc_lAll_ok : (L_iv (-thIv.2, thIv.2)).2 = true := by decide +kernel
private theorem uc_uBox_cr :
    (v2Cross (v2Sub (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1)
      (v2Sub uBoxIv (v2Scale HALF_IV (v2Add (L_iv (-thIv.2, thIv.2)).1 (N_iv (-tauIv.2, tauIv.2)))))).2 < 0 := by decide +kernel
private theorem uc_d2_NL_p : (v2Dist2 (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1).1 > 0 := by decide +kernel
private theorem uc_d2_NL_4 : (v2Dist2 (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1).2 < 4 * ONE := by decide +kernel
private theorem uc_c8_ok : xPt_c8.2 = true := by decide +kernel
private theorem uc_c8_cr : (v2Cross vLTIv (v2Sub xPt_c8.1 LthIv)).2 < 0 := by decide +kernel
private theorem uc_c9_8 :
    checkAllRange 8 (fun kt =>
      let t0 := divFloorNat ((-(25 * P256)) * 8 + Int.ofNat kt * (tauIv.2 + 25 * P256)) 8
      let t1 := divCeilNat ((-(25 * P256)) * 8 + Int.ofNat (kt + 1) * (tauIv.2 + 25 * P256)) 8
      let m := evalMvfBox (-thIv.2) thIv.2 t0 t1
      m.2 && decide (m.1.1.2.1 > 130 * P256)) = true := by decide +kernel
private theorem uc_c10_16 :
    checkAllRange 16 (fun kt =>
      let t0 := divFloorNat ((-tauIv.2) * 16 + Int.ofNat kt * (2 * tauIv.2)) 16
      let t1 := divCeilNat ((-tauIv.2) * 16 + Int.ofNat (kt + 1) * (2 * tauIv.2)) 16
      let m := evalMvfBox (-thIv.2) thIv.2 t0 t1
      m.2 && decide (m.1.1.1.1 > -(34 * P256)) && decide (m.1.1.1.2 < P256)) = true := by decide +kernel
private theorem uc_vLT_x_neg : vLTIv.1.2 < 0 := by decide +kernel
private theorem uc_c11_vLT :
    (ivAdd LthIv.2 (ivDiv (ivMul vLTIv.2 (ivSub (-(34 * P256), P256) LthIv.1)) vLTIv.1)).1 > 130 * P256 := by decide +kernel
private theorem uc_c11_nStar :
    (ivDiv (ivSub CSTAR_IV (ivMul NSTAR_IV.1 (-(34 * P256), P256))) NSTAR_IV.2).1 > 130 * P256 := by decide +kernel
private theorem uc_c11_nBase :
    (ivDiv (ivSub cBaseIv (ivMul nBaseIv.1 (-(34 * P256), P256))) nBaseIv.2).1 > 130 * P256 := by decide +kernel
private theorem uc_130_DpDE : 130 * P256 - DpDEIv.2.2 > ONE := by decide +kernel
private theorem uc_cr_nDp_nDE : (v2Cross nDpIv nDEIv).2 < 0 := by decide +kernel
private theorem uc_cr_nDE_nDp : (v2Cross nDEIv nDpIv).1 > 0 := by decide +kernel
private theorem uc_cr_nCD_nDp : (v2Cross nCDIv nDpIv).2 < 0 := by decide +kernel
private theorem uc_dot_nDp_D1DpDE : (v2Dot nDpIv (v2Sub D1Iv DpDEIv)).1 > 0 := by decide +kernel
private theorem uc_dot_nDE_DpCDDpDE : (v2Dot nDEIv (v2Sub DpCDIv DpDEIv)).2 < 0 := by decide +kernel
private theorem uc_cr_nCD_nCp : (v2Cross nCDIv nCpIv).1 > 0 := by decide +kernel
private theorem uc_dot_nCp_uDC : (v2Dot nCpIv uDCIv).1 > 0 := by decide +kernel
private theorem uc_dot_nDp_uME : (v2Dot nDpIv uMEIv).2 < 0 := by decide +kernel
private theorem uc_tau_gt_25 : tauIv.1 > 25 * P256 := by decide +kernel
private theorem uc_D1E3_uME_neg : (v2Dot (v2Sub D1Iv E3Iv) uMEIv).2 < 0 := by decide +kernel

private lemma gridN_cover {n : Nat} (hn : 0 < n) {x : ℝ} {lo hi : Int} (hlt : lo < hi) (hx : inIv x (lo, hi)) :
    ∃ k < n, inIv x (divFloorNat (lo * Int.ofNat n + Int.ofNat k * (hi - lo)) n,
                     divCeilNat (lo * Int.ofNat n + Int.ofNat (k + 1) * (hi - lo)) n) := by
  have hO := one_pos_R
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  have hlen : 0 < ((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ) := div_pos (by linarith only [hlo]) hO
  set u : ℝ := (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) * (n : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; exact mul_nonneg (div_nonneg (by linarith only [hx.1]) hlen.le) hnR.le
  have hun : u ≤ (n : ℝ) := by
    have h1 : (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) ≤ 1 := by
      rw [div_le_one hlen, sub_div]; linarith only [hx.2]
    dsimp only [u]; nlinarith only [h1, hnR]
  have hbd : ∀ k < n, (k : ℝ) ≤ u → u ≤ (k : ℝ) + 1 →
      inIv x (divFloorNat (lo * Int.ofNat n + Int.ofNat k * (hi - lo)) n,
              divCeilNat (lo * Int.ofNat n + Int.ofNat (k + 1) * (hi - lo)) n) := by
    intro k _ h1 h2
    have hlo_eq : ((lo : ℝ) * (n : ℝ) + (k : ℝ) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) ≤ x := by
      have ha : (k : ℝ) / (n : ℝ) ≤ (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) := by
        rw [div_le_iff₀ hnR]; dsimp only [u] at h1; linarith only [h1]
      have hb := (le_div_iff₀ hlen).mp ha
      have hc : ((lo : ℝ) * (n : ℝ) + (k : ℝ) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) =
          (lo : ℝ) / (ONE : ℝ) + (k : ℝ) / (n : ℝ) * (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) := by field_simp [hO.ne', hnR.ne']
      linarith only [hb, hc]
    have hhi_eq : x ≤ ((lo : ℝ) * (n : ℝ) + ((k : ℝ) + 1) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) := by
      have ha : (x - (lo : ℝ) / (ONE : ℝ)) / (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) ≤ ((k : ℝ) + 1) / (n : ℝ) := by
        rw [le_div_iff₀ hnR]; dsimp only [u] at h2; linarith only [h2]
      have hb := (div_le_iff₀ hlen).mp ha
      have hc : ((lo : ℝ) * (n : ℝ) + ((k : ℝ) + 1) * ((hi : ℝ) - (lo : ℝ))) / ((n : ℝ) * (ONE : ℝ)) =
          (lo : ℝ) / (ONE : ℝ) + ((k : ℝ) + 1) / (n : ℝ) * (((hi : ℝ) - (lo : ℝ)) / (ONE : ℝ)) := by field_simp [hO.ne', hnR.ne']
      linarith only [hb, hc]
    refine ⟨le_trans ?_ hlo_eq, le_trans hhi_eq ?_⟩
    · have hfl := divFloorNat_le (lo * Int.ofNat n + Int.ofNat k * (hi - lo)) hn
      rw [div_le_div_iff₀ hO (mul_pos hnR hO)]
      simp only [Int.ofNat_eq_natCast] at hfl ⊢; push_cast at hfl; nlinarith only [hfl, hO]
    · have hcl := le_divCeilNat (lo * Int.ofNat n + Int.ofNat (k + 1) * (hi - lo)) hn
      rw [div_le_div_iff₀ (mul_pos hnR hO) hO]
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one] at hcl ⊢; push_cast at hcl; nlinarith only [hcl, hO]
  by_cases htop : u = (n : ℝ)
  · refine ⟨n - 1, Nat.sub_lt hn (by decide), hbd (n - 1) (Nat.sub_lt hn (by decide)) ?_ ?_⟩
    · have : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
      linarith only [htop, this]
    · have : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
      linarith only [htop, this]
  · set k := Nat.floor u
    have hk : k < n := (Nat.floor_lt hu0).mpr (lt_of_le_of_ne hun htop)
    exact ⟨k, hk, hbd k hk (Nat.floor_le hu0) (Nat.lt_floor_add_one u).le⟩

lemma orbiform_dist_G_E3_le_one {O : Set Plane} (hO : IsOrbiform O) (hOS : O ⊆ slantedPal σ_rad)
    {z : Plane} (hzO : z ∈ O)
    (hG_dir : 0 ≤ dot2 (z - G_R) uDC_R) (hE_dir : 0 ≤ dot2 (z - E3_R) uME_R) :
    ‖z - G_R‖ ≤ 1 ∧ ‖z - E3_R‖ ≤ 1 := by
  have hO1 := one_pos_R
  obtain ⟨_, _, _, ⟨qE, hqEO, tE, htE, hqE_eq⟩, ⟨qG, hqGO, tG, htG, hqG_eq⟩⟩ := orbiform_contact_points hO hOS
  constructor
  · have htG_pos : 0 < tG_R := by
      have hp : tGIv.1 > 0 := by decide +kernel
      linarith only [inIv_tG.1, div_pos (by exact_mod_cast hp : (0 : ℝ) < (tGIv.1 : ℝ)) hO1]
    have hG_dot : 0 ≤ dot2 (G_R - z) (D1_R - G_R) := by
      have h1 : D1_R - G_R = (-tG_R) • uDC_R := by unfold G_R; module
      have h2 : G_R - z = -(z - G_R) := by ring
      rw [h1, h2, dot2_neg_left, dot2_smul_right]; nlinarith only [htG_pos, hG_dir]
    have hsp : qG - z = (G_R - z) + tG • (D1_R - G_R) := by rw [hqG_eq]; module
    have hsq : ‖z - G_R‖ ^ 2 ≤ ‖z - qG‖ ^ 2 := by
      rw [show ‖z - qG‖ = ‖qG - z‖ from norm_sub_rev _ _, show ‖z - G_R‖ = ‖G_R - z‖ from norm_sub_rev _ _,
        hsp, norm_add_sq_dot2, dot2_smul_right]
      nlinarith only [htG.1, hG_dot, sq_nonneg ‖tG • (D1_R - G_R)‖]
    have hzq : ‖z - qG‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 z hzO qG hqGO
    nlinarith only [hsq, hzq, norm_nonneg (z - G_R), norm_nonneg (z - qG)]
  · have hE3_DE : dot2 nDE_R E3_R = 1 / 2 := (lineInterReal_eq (by
      have hn : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
      have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR])).1
    have hD1E3_ray : D1_R - E3_R = (dot2 (D1_R - E3_R) uME_R) • uME_R := by
      have hperp : dot2 nDE_R (D1_R - E3_R) = 0 := by rw [dot2_sub_right, D1_on_CD_DE.2, hE3_DE, sub_self]
      have hs3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hc' : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
        rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
      have hsi' : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      unfold dot2 nDE_R unitVec at hperp; rw [hc', hsi'] at hperp; simp only [Complex.sub_re, Complex.sub_im] at hperp
      apply Complex.ext
      · simp only [Complex.smul_re, smul_eq_mul, dot2, uME_R, Complex.sub_re, Complex.sub_im]
        linear_combination -(1 / 2 : ℝ) * hperp - ((D1_R.re - E3_R.re) / 4) * hs3m
      · simp only [Complex.smul_im, smul_eq_mul, dot2, uME_R, Complex.sub_re, Complex.sub_im]
        linear_combination -(Real.sqrt 3 / 2) * hperp - ((D1_R.im - E3_R.im) / 4) * hs3m
    have hD1E3_neg : dot2 (D1_R - E3_R) uME_R < 0 :=
      lt_of_le_of_lt (inIv_v2Dot (inVec2_sub inVec2_D1 inVec2_E3) inVec2_uME).2
        (div_neg_of_neg_of_pos (by exact_mod_cast uc_D1E3_uME_neg) hO1)
    have hE_dot : 0 ≤ dot2 (E3_R - z) (D1_R - E3_R) := by
      have h2 : E3_R - z = -(z - E3_R) := by ring
      rw [hD1E3_ray, h2, dot2_neg_left, dot2_smul_right]; nlinarith only [hD1E3_neg, hE_dir]
    have hsp : qE - z = (E3_R - z) + tE • (D1_R - E3_R) := by rw [hqE_eq]; module
    have hsq : ‖z - E3_R‖ ^ 2 ≤ ‖z - qE‖ ^ 2 := by
      rw [show ‖z - qE‖ = ‖qE - z‖ from norm_sub_rev _ _, show ‖z - E3_R‖ = ‖E3_R - z‖ from norm_sub_rev _ _,
        hsp, norm_add_sq_dot2, dot2_smul_right]
      nlinarith only [htE.1, hE_dot, sq_nonneg ‖tE • (D1_R - E3_R)‖]
    have hzq : ‖z - qE‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 z hzO qE hqEO
    nlinarith only [hsq, hzq, norm_nonneg (z - E3_R), norm_nonneg (z - qE)]

lemma exists_st_of_upper_corner {z : Plane}
    (hz_re : z.re ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) (hz_im : z.im ∈ Icc (115 / 256 : ℝ) (154 / 256))
    (hG : ‖z - G_R‖ ≤ 1) (hLth : 1 ≤ ‖z - Lth_R‖)
    (hE3 : ‖z - E3_R‖ ≤ 1) (hNm : 1 ≤ ‖z - N_real (-tau_R)‖) :
    ∃ s ∈ Icc (-th_R) th_R, ∃ t ∈ Icc (-tau_R) tau_R, z = X_real s t := by
  have hO1 := one_pos_R
  have hL_cont : Continuous (fun s => ‖z - L_real s‖) := by
    have hLc : Continuous L_real := by
      have heq : L_real = fun s : ℝ => ((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) : ℝ) : ℂ) +
          (((-(1 / 2 : ℝ) + Real.cos (-(Real.pi / 6) - s) - 1) / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
        funext s; apply Complex.ext <;> (simp only [L_real, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
      rw [heq]; fun_prop
    exact (continuous_const.sub hLc).norm
  have hN_cont : Continuous (fun t => ‖z - N_real t‖) := by
    have hNc : Continuous N_real := by unfold N_real; exact continuous_const.add (continuous_id.smul continuous_const)
    exact (continuous_const.sub hNc).norm
  obtain ⟨s, hs, hs_eq⟩ : ∃ s ∈ Icc (-th_R) th_R, ‖z - L_real s‖ = 1 :=
    intermediate_value_Icc (by linarith only [th_R_pos]) hL_cont.continuousOn
      ⟨by rw [L_real_neg_th_eq_G]; exact hG, hLth⟩
  obtain ⟨t, ht, ht_eq⟩ : ∃ t ∈ Icc (-tau_R) tau_R, ‖z - N_real t‖ = 1 :=
    intermediate_value_Icc' (by linarith only [tau_R_pos]) hN_cont.continuousOn
      ⟨by rw [N_real_tau_eq_E3]; exact hE3, hNm⟩
  have h115 : ((115 * P256 : Int) : ℝ) / (ONE : ℝ) = 115 / 256 := by simpa using P256_mul_div 115
  have h154 : ((154 * P256 : Int) : ℝ) / (ONE : ℝ) = 154 / 256 := by simpa using P256_mul_div 154
  have hz_box : inVec2 z uBoxIv := by
    unfold uBoxIv
    exact ⟨⟨by linarith only [hz_re.1, inIv_half.2, (show ((-HALF_IV.2 : Int) : ℝ) / (ONE : ℝ) = -((HALF_IV.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
      le_trans hz_re.2 inIv_half.2⟩, ⟨by linarith only [h115, hz_im.1], by linarith only [h154, hz_im.2]⟩⟩
  have hs_in : inIv s (-thIv.2, thIv.2) := ⟨by linarith only [hs.1, inIv_th.2, (show ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)], le_trans hs.2 inIv_th.2⟩
  have ht_in : inIv t (-tauIv.2, tauIv.2) := ⟨by linarith only [ht.1, inIv_tau.2, (show ((-tauIv.2 : Int) : ℝ) / (ONE : ℝ) = -((tauIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)], le_trans ht.2 inIv_tau.2⟩
  have hL_in := inVec2_L_real hs_in uc_lAll_ok
  have hN_in := inVec2_N_real ht_in
  have hmid_in : inVec2 ((L_real s + N_real t) / 2) (v2Scale HALF_IV (v2Add (L_iv (-thIv.2, thIv.2)).1 (N_iv (-tauIv.2, tauIv.2)))) := by
    have hsp : (L_real s + N_real t) / 2 = ((1 / 2 : ℝ) : ℂ) * (L_real s + N_real t) := by
      apply Complex.ext <;> simp <;> ring
    rw [hsp]
    simpa [Complex.real_smul] using inVec2_scale inIv_half (inVec2_add hL_in hN_in)
  have hcr_neg : cross2 (N_real t - L_real s) (z - (L_real s + N_real t) / 2) ≤ 0 := by
    have h1 := inIv_v2Cross (inVec2_sub hN_in hL_in) (inVec2_sub hz_box hmid_in)
    have hR : ((v2Cross (v2Sub (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1)
      (v2Sub uBoxIv (v2Scale HALF_IV (v2Add (L_iv (-thIv.2, thIv.2)).1 (N_iv (-tauIv.2, tauIv.2)))))).2 : ℝ) / (ONE : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast uc_uBox_cr) hO1
    linarith only [h1.2, hR]
  have hd2_p : 0 < ‖N_real t - L_real s‖ ^ 2 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast uc_d2_NL_p) hO1) (inIv_v2Dist2 hN_in hL_in).1
  have hd2_le : ‖N_real t - L_real s‖ ^ 2 ≤ 4 := by
    have hR : ((v2Dist2 (N_iv (-tauIv.2, tauIv.2)) (L_iv (-thIv.2, thIv.2)).1).2 : ℝ) / (ONE : ℝ) < ((4 * ONE : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast uc_d2_NL_4
    have h4 : ((4 * ONE : Int) : ℝ) / (ONE : ℝ) = 4 := by push_cast; field_simp [hO1.ne']
    linarith only [(inIv_v2Dist2 hN_in hL_in).2, hR, h4]
  exact ⟨s, hs, t, ht, eq_circleCircleReal_true hd2_p hd2_le hs_eq ht_eq hcr_neg⟩

private lemma evalMvfBox_re_bounds {s0 s1 t0 t1 lo hi : Int} {s t : ℝ}
    (hs : inIv s (s0, s1)) (ht : inIv t (t0, t1))
    (hok : (evalMvfBox s0 s1 t0 t1).2 = true)
    (hlo : (evalMvfBox s0 s1 t0 t1).1.1.1.1 > lo)
    (hhi : (evalMvfBox s0 s1 t0 t1).1.1.1.2 < hi) :
    inIv (X_real s t).re (lo, hi) := by
  have hO1 := one_pos_R
  have hmvf := (evalMvfBox_sound hs ht hok).1
  exact ⟨le_trans (by rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hlo.le) hmvf.1.1,
         le_trans hmvf.1.2 (by rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast hhi.le)⟩

private lemma evalMvfBox_im_gt {s0 s1 t0 t1 lo : Int} {s t : ℝ}
    (hs : inIv s (s0, s1)) (ht : inIv t (t0, t1))
    (hok : (evalMvfBox s0 s1 t0 t1).2 = true)
    (hlo : (evalMvfBox s0 s1 t0 t1).1.1.2.1 > lo) :
    (lo : ℝ) / (ONE : ℝ) < (X_real s t).im := by
  have hO1 := one_pos_R
  have hmvf := (evalMvfBox_sound hs ht hok).1
  have hR : (lo : ℝ) / (ONE : ℝ) < ((evalMvfBox s0 s1 t0 t1).1.1.2.1 : ℝ) / (ONE : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hlo
  linarith only [hmvf.2.1, hR]

lemma inAHstar_st_im_gt {s t : ℝ} (hs : s ∈ Icc (-th_R) th_R) (ht : t ∈ Icc (-tau_R) tau_R)
    (hA : inAHstar_st s t) : 130 / 256 < (X_real s t).im := by
  have hO1 := one_pos_R
  have h130 : ((130 * P256 : Int) : ℝ) / (ONE : ℝ) = 130 / 256 := by simpa using P256_mul_div 130
  have h25 : ((25 * P256 : Int) : ℝ) / (ONE : ℝ) = 25 / 256 := by simpa using P256_mul_div 25
  have hm25 : ((-(25 * P256) : Int) : ℝ) / (ONE : ℝ) = -(25 / 256) := by simpa using P256_neg_mul_div 25
  have hs_in : inIv s (-thIv.2, thIv.2) :=
    ⟨by linarith only [hs.1, inIv_th.2, (show ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
     le_trans hs.2 inIv_th.2⟩
  have ht_in : inIv t (-tauIv.2, tauIv.2) :=
    ⟨by linarith only [ht.1, inIv_tau.2, (show ((-tauIv.2 : Int) : ℝ) / (ONE : ℝ) = -((tauIv.2 : ℝ) / (ONE : ℝ)) by push_cast; ring)],
     le_trans ht.2 inIv_tau.2⟩
  have htau_pos_i : -tauIv.2 < tauIv.2 := by
    have h2 : (0 : Int) < tauIv.2 := by
      have : (0 : ℝ) < (tauIv.2 : ℝ) / (ONE : ℝ) := lt_of_lt_of_le tau_R_pos inIv_tau.2
      exact_mod_cast (div_pos_iff_of_pos_right hO1).mp this
    omega
  have hx_bd : inIv (X_real s t).re (-(34 * P256), P256) := by
    obtain ⟨kt, hkt, htb⟩ := gridN_cover (by decide : 0 < 16) htau_pos_i ht_in
    have hcell := checkAllRange_sound uc_c10_16 kt hkt
    dsimp only at hcell
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
    have htb' : inIv t (divFloorNat ((-tauIv.2) * 16 + Int.ofNat kt * (2 * tauIv.2)) 16,
                        divCeilNat ((-tauIv.2) * 16 + Int.ofNat (kt + 1) * (2 * tauIv.2)) 16) := by
      simpa [two_mul, sub_neg_eq_add] using htb
    exact evalMvfBox_re_bounds hs_in htb' hcell.1.1 hcell.1.2 hcell.2
  have hgt_of_tge : -(25 / 256 : ℝ) ≤ t → 130 / 256 < (X_real s t).im := by
    intro ht_ge
    have htGood_lt : -(25 * P256) < tauIv.2 := by decide +kernel
    obtain ⟨kt, hkt, htb⟩ := gridN_cover (by decide : 0 < 8) htGood_lt ⟨by linarith only [hm25, ht_ge], ht_in.2⟩
    have hcell := checkAllRange_sound uc_c9_8 kt hkt
    dsimp only at hcell
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
    have htb' : inIv t (divFloorNat ((-(25 * P256)) * 8 + Int.ofNat kt * (tauIv.2 + 25 * P256)) 8,
                        divCeilNat ((-(25 * P256)) * 8 + Int.ofNat (kt + 1) * (tauIv.2 + 25 * P256)) 8) := by
      simpa [sub_neg_eq_add] using htb
    have hlt' := evalMvfBox_im_gt hs_in htb' hcell.1 hcell.2
    linarith only [hlt', h130]
  rcases hA with hAH | hns
  · unfold inAH_st at hAH
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hns0 : ¬ (0 < s) := by linarith only [hs_neg]
      simp only [hns0, hs_neg, ↓reduceIte] at hAH
      have ht_ge : -(25 / 256 : ℝ) ≤ t := by
        by_contra hlt; push Not at hlt
        have h25_lt_tau : (25 / 256 : ℝ) < tau_R := by
          have hR : ((25 * P256 : Int) : ℝ) / (ONE : ℝ) < (tauIv.1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast uc_tau_gt_25
          linarith only [h25, hR, inIv_tau.1]
        have hpt_in : inVec2 (X_real th_R (25 / 256)) xPt_c8.1 :=
          inVec2_X_real inIv_th ⟨by linarith only [h25], by linarith only [h25]⟩ uc_c8_ok
        have hpt_AH : inAH_right (X_real th_R (25 / 256)) := Or.inl (lt_of_le_of_lt
          (inIv_v2Cross inVec2_vLT (inVec2_sub hpt_in inVec2_Lth)).2
          (div_neg_of_neg_of_pos (by exact_mod_cast uc_c8_cr) hO1))
        have hup : inAH_right (X_real (-s) (-t)) := inAH_right_upward_closed (s := th_R) (s' := -s) (t := 25 / 256) (t' := -t)
          ⟨by linarith only [th_R_pos], le_refl _⟩ ⟨by linarith only [hs_neg, th_R_pos], by linarith only [hs.1]⟩
          ⟨by linarith only [tau_R_pos], h25_lt_tau.le⟩ ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
          (by linarith only [hs.1]) (by linarith only [hlt]) hpt_AH
        unfold inAH_right at hup; rcases hup with h1 | h1 <;> linarith only [hAH.1, hAH.2, h1]
      exact hgt_of_tge ht_ge
    · simp only [lt_irrefl, ↓reduceIte] at hAH
      exact hgt_of_tge (by linarith only [hAH])
    · simp only [hs_pos, ↓reduceIte] at hAH
      rcases hAH with hcr | hnb
      · have hvx_neg : vLT_R.re < 0 := lt_of_le_of_lt inVec2_vLT.1.2 (div_neg_of_neg_of_pos (by exact_mod_cast uc_vLT_x_neg) hO1)
        have him : Lth_R.im + vLT_R.im * ((X_real s t).re - Lth_R.re) / vLT_R.re < (X_real s t).im := by
          have h1 : vLT_R.re * ((X_real s t).im - Lth_R.im) < vLT_R.im * ((X_real s t).re - Lth_R.re) := by
            unfold cross2 at hcr; simp only [Complex.sub_re, Complex.sub_im] at hcr; linarith only [hcr]
          have h2 : vLT_R.im * ((X_real s t).re - Lth_R.re) / vLT_R.re < (X_real s t).im - Lth_R.im := by
            rw [div_lt_iff_of_neg hvx_neg]; linarith only [h1]
          linarith only [h2]
        have hin := inIv_add inVec2_Lth.2 (inIv_div (inIv_mul inVec2_vLT.2 (inIv_sub hx_bd inVec2_Lth.1)) inVec2_vLT.1 (Or.inr uc_vLT_x_neg))
        have hR : ((130 * P256 : Int) : ℝ) / (ONE : ℝ) <
            ((ivAdd LthIv.2 (ivDiv (ivMul vLTIv.2 (ivSub (-(34 * P256), P256) LthIv.1)) vLTIv.1)).1 : ℝ) / (ONE : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast uc_c11_vLT
        linarith only [him, hin.1, hR, h130]
      · have hny_pos : 0 < nBase_R.im := by
          have hp : nBaseIv.2.1 > 0 := by decide +kernel
          exact lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hO1) inVec2_nBase.2.1
        have him : (cBase_R - nBase_R.re * (X_real s t).re) / nBase_R.im < (X_real s t).im := by
          rw [div_lt_iff₀ hny_pos]; unfold dot2 at hnb; linarith only [hnb]
        have hin := inIv_div (inIv_sub inIv_cBase (inIv_mul inVec2_nBase.1 hx_bd)) inVec2_nBase.2 (Or.inl (by decide +kernel))
        have hR : ((130 * P256 : Int) : ℝ) / (ONE : ℝ) <
            ((ivDiv (ivSub cBaseIv (ivMul nBaseIv.1 (-(34 * P256), P256))) nBaseIv.2).1 : ℝ) / (ONE : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast uc_c11_nBase
        linarith only [him, hin.1, hR, h130]
  · have hny_pos : 0 < nStar_R.im := by unfold nStar_R; norm_num
    have him : (cStar_R - nStar_R.re * (X_real s t).re) / nStar_R.im < (X_real s t).im := by
      rw [div_lt_iff₀ hny_pos]; unfold dot2 at hns; linarith only [hns]
    have hin := inIv_div (inIv_sub inIv_cStar (inIv_mul inVec2_nStar.1 hx_bd)) inVec2_nStar.2 (Or.inl (by decide +kernel))
    have hR : ((130 * P256 : Int) : ℝ) / (ONE : ℝ) <
        ((ivDiv (ivSub CSTAR_IV (ivMul NSTAR_IV.1 (-(34 * P256), P256))) NSTAR_IV.2).1 : ℝ) / (ONE : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast uc_c11_nStar
    linarith only [him, hin.1, hR, h130]

lemma N_neg_tau_eq_DpDE : N_real (-tau_R) = DpDE_R := by
  have hO1 := one_pos_R
  have h1 : N_real (-tau_R) = refl60 E3_R := by rw [← refl60_N_real, N_real_tau_eq_E3]
  rw [h1]
  have hE3 : dot2 nDE_R E3_R = 1 / 2 ∧ dot2 nE_R E3_R = 1 / 2 := lineInterReal_eq (by
    have hn : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
    linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR])
  have hdet : cross2 nDE_R nDp_R ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast uc_cr_nDE_nDp) hO1) (inIv_v2Cross inVec2_nDE inVec2_nDp).1)
  have hDp := lineInterReal_eq (d1 := 1 / 2) (d2 := 1 / 2) hdet
  have hr_nDE : dot2 nDE_R (refl60 E3_R) = 1 / 2 := by
    unfold nDE_R refl60; rw [dot2_unitVec_reflIso]
    rw [unitVec_eq_of_sub_int_mul_two_pi 1 (by push_cast; ring : 2 * (Real.pi / 3) - (-2 * Real.pi / 3) - (-2 * Real.pi / 3) = (1 : ℤ) * (2 * Real.pi))]
    exact hE3.1
  have hr_nDp : dot2 nDp_R (refl60 E3_R) = 1 / 2 := by
    unfold nDp_R refl60; rw [dot2_unitVec_reflIso]
    rw [unitVec_eq_of_sub_int_mul_two_pi 1 (by unfold degToRad; push_cast; ring : 2 * (Real.pi / 3) - degToRad (-457747) 5000 - degToRad (-742253) 5000 = (1 : ℤ) * (2 * Real.pi))]
    exact hE3.2
  set d := refl60 E3_R - DpDE_R
  have hz1 : dot2 nDE_R d = 0 := by dsimp only [d]; unfold DpDE_R; rw [dot2_sub_right, hr_nDE, hDp.1, sub_self]
  have hz2 : dot2 nDp_R d = 0 := by dsimp only [d]; unfold DpDE_R; rw [dot2_sub_right, hr_nDp, hDp.2, sub_self]
  unfold dot2 at hz1 hz2
  have hdx : cross2 nDE_R nDp_R * d.re = 0 := by unfold cross2; linear_combination nDp_R.im * hz1 - nDE_R.im * hz2
  have hdy : cross2 nDE_R nDp_R * d.im = 0 := by unfold cross2; linear_combination -nDp_R.re * hz1 + nDE_R.re * hz2
  have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet) ((mul_eq_zero.mp hdy).resolve_left hdet)
  linear_combination hd0

lemma Lth_eq_CpCD : Lth_R = CpCD_R := by
  have hO1 := one_pos_R
  have hF3_eq : dot2 nEF_R F3_R = 1 / 2 ∧ dot2 nF_R F3_R = 1 / 2 := lineInterReal_eq (by
    have hn : (v2Cross nEFIv nFIv).2 < 0 := by decide +kernel
    have hR : ((v2Cross nEFIv nFIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
    linarith only [(inIv_v2Cross inVec2_nEF inVec2_nF).2, hR])
  have hrL_re : (refl60 Lth_R).re = -(1 / 2 : ℝ) := by
    have h1 : dot2 nEF_R (refl60 Lth_R) = 1 / 2 := by
      unfold nEF_R refl60; rw [dot2_unitVec_reflIso]
      rw [show 2 * (Real.pi / 3) - Real.pi = -Real.pi / 3 by ring]; exact L_real_on_CD th_R
    unfold dot2 nEF_R unitVec at h1; simp at h1; linarith only [h1]
  have hF3_re : F3_R.re = -(1 / 2 : ℝ) := by
    have h1 := hF3_eq.1; unfold dot2 nEF_R unitVec at h1; simp at h1; linarith only [h1]
  have hrL_dist : ‖G_R - refl60 Lth_R‖ = 1 := by
    unfold Lth_R; rw [← L_real_neg_th_eq_G]; simpa using refl60_L_dist_one (-th_R)
  have hF3_dist : ‖G_R - F3_R‖ = 1 := by
    have hdisc : 0 ≤ (2 * dot2 (D1_R - F3_R) uDC_R) ^ 2 - 4 * (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1) := by
      have hp : (ivSub (ivSq (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2))
        (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4)).1 > 0 := by decide +kernel
      have h1 := inIv_sub (inIv_sq (inIv_scaleInt (inIv_v2Dot (inVec2_sub inVec2_D1 inVec2_F3) inVec2_uDC) 2))
        (inIv_scaleInt (inIv_sub (inIv_v2Dot (inVec2_sub inVec2_D1 inVec2_F3) (inVec2_sub inVec2_D1 inVec2_F3)) inIv_one) 4)
      have hR : (0 : ℝ) < ((ivSub (ivSq (ivScaleInt (v2Dot (v2Sub D1Iv F3Iv) uDCIv) 2))
        (ivScaleInt (ivSub (v2Dot (v2Sub D1Iv F3Iv) (v2Sub D1Iv F3Iv)) ONE_IV) 4)).1 : ℝ) / (ONE : ℝ) :=
        div_pos (by exact_mod_cast hp) hO1
      have hR' := lt_of_lt_of_le hR h1.1
      push_cast at hR'; nlinarith only [hR']
    have hu_norm : ‖uDC_R‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; unfold uDC_R; dsimp only
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith only [hs3]
    have hsq : ‖G_R - F3_R‖ ^ 2 = 1 := by
      have hsp : G_R - F3_R = (D1_R - F3_R) + tG_R • uDC_R := by unfold G_R; ring
      rw [hsp, norm_add_sq_dot2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, mul_one,
        dot2_smul_right, ← dot2_self]
      have htG_eq : tG_R ^ 2 + (2 * dot2 (D1_R - F3_R) uDC_R) * tG_R + (dot2 (D1_R - F3_R) (D1_R - F3_R) - 1) = 0 := by
        unfold tG_R; dsimp only; have hrt := Real.sq_sqrt hdisc; nlinarith only [hrt]
      linarith only [htG_eq]
    nlinarith only [hsq, norm_nonneg (G_R - F3_R)]
  have hgt_G : G_R.im < (refl60 Lth_R).im ∧ G_R.im < F3_R.im := by
    have hchk : decide (GIv.2.2 < (v2Refl60 LthIv).2.1 && GIv.2.2 < F3Iv.2.1) = true := by decide +kernel
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hchk
    have hr_in := inVec2_v2Refl60 inVec2_Lth
    have h1 : (GIv.2.2 : ℝ) / (ONE : ℝ) < ((v2Refl60 LthIv).2.1 : ℝ) / (ONE : ℝ) := by rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hchk.1
    have h2 : (GIv.2.2 : ℝ) / (ONE : ℝ) < (F3Iv.2.1 : ℝ) / (ONE : ℝ) := by rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast hchk.2
    exact ⟨by linarith only [inVec2_G.2.2, hr_in.2.1, h1], by linarith only [inVec2_G.2.2, inVec2_F3.2.1, h2]⟩
  have hrL_eq_F3 : refl60 Lth_R = F3_R := by
    have hsq1 : (G_R.re - (refl60 Lth_R).re) ^ 2 + (G_R.im - (refl60 Lth_R).im) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hrL_dist; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h; linarith only [h]
    have hsq2 : (G_R.re - F3_R.re) ^ 2 + (G_R.im - F3_R.im) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hF3_dist; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h; linarith only [h]
    rw [hrL_re] at hsq1; rw [hF3_re] at hsq2
    apply Complex.ext
    · rw [hrL_re, hF3_re]
    · nlinarith only [hsq1, hsq2, hgt_G.1, hgt_G.2]
  have hL_eq_rF3 : Lth_R = refl60 F3_R := by rw [← hrL_eq_F3, refl60_invol]
  have hdet : cross2 nCD_R nCp_R ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast uc_cr_nCD_nCp) hO1) (inIv_v2Cross inVec2_nCD inVec2_nCp).1)
  have hCp := lineInterReal_eq (d1 := 1 / 2) (d2 := 1 / 2) hdet
  have hL_Cp : dot2 nCp_R Lth_R = 1 / 2 := by
    rw [hL_eq_rF3]; unfold nCp_R refl60; rw [dot2_unitVec_reflIso]
    rw [show 2 * (Real.pi / 3) - degToRad (-157747) 5000 = degToRad 757747 5000 by unfold degToRad; ring]
    exact hF3_eq.2
  set d := Lth_R - CpCD_R
  have hz1 : dot2 nCD_R d = 0 := by dsimp only [d]; unfold Lth_R CpCD_R; rw [dot2_sub_right, L_real_on_CD th_R, hCp.1, sub_self]
  have hz2 : dot2 nCp_R d = 0 := by dsimp only [d]; unfold CpCD_R; rw [dot2_sub_right, hL_Cp, hCp.2, sub_self]
  unfold dot2 at hz1 hz2
  have hdx : cross2 nCD_R nCp_R * d.re = 0 := by unfold cross2; linear_combination nCp_R.im * hz1 - nCD_R.im * hz2
  have hdy : cross2 nCD_R nCp_R * d.im = 0 := by unfold cross2; linear_combination -nCp_R.re * hz1 + nCD_R.re * hz2
  have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet) ((mul_eq_zero.mp hdy).resolve_left hdet)
  linear_combination hd0

theorem prop9_enter_AHstar {O : Set Plane} (hO : IsOrbiform O) (hOS : O ⊆ slantedPal σ_rad)
    (hA : ∃ z ∈ O, inAHstar_pt z) :
    supportFn O nDp_R ≤ 1 / 2 ∧
    supportFn O nFp_R ≤ 1 / 2 ∧
    refl60 '' O ⊆ slantedPal σ_rad ∧
    (∀ z ∈ refl60 '' O, z ∉ E_H) ∧
    (∃ s ∈ Icc (-th_R) th_R, L_real s ∈ O) ∧
    (∃ t ∈ Icc (-tau_R) tau_R, N_real t ∈ O) := by
  have hO1 := one_pos_R
  obtain ⟨hOhex, _, _⟩ := slantedPal_iff_cuts.mp hOS
  obtain ⟨p1, hp1O, s1, hs1, t1, ht1, rfl, hA1⟩ := hA
  have hp1_im : 130 / 256 < (X_real s1 t1).im := inAHstar_st_im_gt hs1 ht1 hA1
  have h130 : ((130 * P256 : Int) : ℝ) / (ONE : ℝ) = 130 / 256 := by simpa using P256_mul_div 130
  have hDp_le : supportFn O nDp_R ≤ 1 / 2 := by
    rw [hO.supportFn_le_iff]; intro q hqO
    by_contra hgt; push Not at hgt
    have hDp_g : cross2 nDp_R nDE_R ≠ 0 ∧ dot2 nDp_R DpDE_R = 1 / 2 ∧ dot2 nDE_R DpDE_R = 1 / 2 ∧
        dot2 nDE_R D1_R = 1 / 2 ∧ dot2 nDp_R DpCD_R = 1 / 2 ∧
        0 < dot2 nDp_R (D1_R - DpDE_R) ∧ dot2 nDE_R (DpCD_R - DpDE_R) < 0 := by
      have h1 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast uc_cr_nDE_nDp) hO1)
        (inIv_v2Cross inVec2_nDE inVec2_nDp).1))
      have h2 := lineInterReal_eq (d1 := 1/2) (d2 := 1/2) (ne_of_lt (lt_of_le_of_lt (inIv_v2Cross inVec2_nCD inVec2_nDp).2
        (div_neg_of_neg_of_pos (by exact_mod_cast uc_cr_nCD_nDp) hO1)))
      exact ⟨ne_of_lt (lt_of_le_of_lt (inIv_v2Cross inVec2_nDp inVec2_nDE).2 (div_neg_of_neg_of_pos (by exact_mod_cast uc_cr_nDp_nDE) hO1)),
        h1.2, h1.1, D1_on_CD_DE.2, h2.2,
        lt_of_lt_of_le (div_pos (by exact_mod_cast uc_dot_nDp_D1DpDE) hO1) (inIv_v2Dot inVec2_nDp (inVec2_sub inVec2_D1 inVec2_DpDE)).1,
        lt_of_le_of_lt (inIv_v2Dot inVec2_nDE (inVec2_sub inVec2_DpCD inVec2_DpDE)).2 (div_neg_of_neg_of_pos (by exact_mod_cast uc_dot_nDE_DpCDDpDE) hO1)⟩
    have hDpDE_lt : DpDE_R.im < 130 / 256 - 1 := by
      have hR : (1 : ℝ) < ((130 * P256 - DpDEIv.2.2 : Int) : ℝ) / (ONE : ℝ) := by
        rw [lt_div_iff₀ hO1, one_mul]; exact_mod_cast uc_130_DpDE
      rw [Int.cast_sub, sub_div, h130] at hR; linarith only [inVec2_DpDE.2.2, hR]
    have hq_im : q.im ≤ DpDE_R.im := by
      have h1 : D1_R.im ≤ DpDE_R.im := by
        have h : D1Iv.2.2 < DpDEIv.2.1 := by decide +kernel
        have hR : (D1Iv.2.2 : ℝ) / (ONE : ℝ) < (DpDEIv.2.1 : ℝ) / (ONE : ℝ) := by rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast h
        linarith only [inVec2_D1.2.2, inVec2_DpDE.2.1, hR]
      have h2 : DpCD_R.im ≤ DpDE_R.im := by
        have h : DpCDIv.2.2 < DpDEIv.2.1 := by decide +kernel
        have hR : (DpCDIv.2.2 : ℝ) / (ONE : ℝ) < (DpDEIv.2.1 : ℝ) / (ONE : ℝ) := by rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast h
        linarith only [inVec2_DpCD.2.2, inVec2_DpDE.2.1, hR]
      have hle := tri_cone_dot_le hDp_g.1 hDp_g.2.1 hDp_g.2.2.1 hDp_g.2.2.2.1 hDp_g.2.2.2.2.1
        hDp_g.2.2.2.2.2.1 hDp_g.2.2.2.2.2.2 hgt.le (hOhex hqO).2.2.2.2.1 (w := Complex.I)
        (by unfold dot2; simp; linarith only [h1]) (by unfold dot2; simp; linarith only [h2])
      simpa [dot2] using hle
    have hdist : ‖X_real s1 t1 - q‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hp1O q hqO
    have him_le : (X_real s1 t1).im - q.im ≤ ‖X_real s1 t1 - q‖ := by
      have h := Complex.abs_im_le_norm (X_real s1 t1 - q); simp only [Complex.sub_im] at h
      exact le_trans (le_abs_self _) h
    linarith only [hp1_im, hDpDE_lt, hq_im, hdist, him_le]
  obtain ⟨_, _, _, ⟨qE, hqEO, tE, htE, hqE_eq⟩, ⟨qG, hqGO, tG, htG, hqG_eq⟩⟩ := orbiform_contact_points hO hOS
  have hG_CD : dot2 nCD_R G_R = 1 / 2 := by rw [← L_real_neg_th_eq_G]; exact L_real_on_CD (-th_R)
  have hqG_CD : dot2 nCD_R qG = 1 / 2 := by
    rw [hqG_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, hG_CD, D1_on_CD_DE.1]; ring
  have hqG_ge_Lth : dot2 uDC_R Lth_R ≤ dot2 uDC_R qG := by
    by_contra hlt; push Not at hlt
    set α : ℝ := dot2 uDC_R (Lth_R - qG)
    have hα_pos : 0 < α := by dsimp only [α]; rw [dot2_sub_right]; linarith only [hlt]
    have hq_eq : qG = Lth_R - α • uDC_R := by
      have hperp : dot2 nCD_R (Lth_R - qG) = 0 := by rw [dot2_sub_right]; unfold Lth_R; rw [L_real_on_CD th_R, hqG_CD, sub_self]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc' : Real.cos (-Real.pi / 3) = 1 / 2 := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
      have hsi' : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
      unfold dot2 nCD_R unitVec at hperp; rw [hc', hsi'] at hperp; simp only [Complex.sub_re, Complex.sub_im] at hperp
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, α, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination -(1 / 2) * hperp + ((Lth_R.re - qG.re) / 4) * hs3
      · simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, α, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
        linear_combination (Real.sqrt 3 / 2) * hperp + ((Lth_R.im - qG.im) / 4) * hs3
    have hp1_Lth : 1 ≤ ‖X_real s1 t1 - Lth_R‖ := by
      by_contra hlt1; push Not at hlt1
      have hle := dist_L_le_one_imp_le hs1 ht1 ⟨by linarith only [th_R_pos], le_refl _⟩ hlt1.le
      have hseq : s1 = th_R := le_antisymm hs1.2 hle
      subst hseq
      have hg := stage2_global_props hs1 ht1
      have h1 := (circleCircleReal_dist_and_branch (flipSign := true) hg.1.1 hg.1.2.le).1
      unfold X_real Lth_R at hlt1; linarith only [hlt1, h1]
    have hdot_nn : 0 ≤ dot2 (X_real s1 t1 - Lth_R) uDC_R := by
      have hf := stage2_f_nonneg hs1 ht1
      have hL_ge : dot2 (L_real th_R) uDC_R ≤ dot2 (L_real s1) uDC_R := by
        have hth_lt : th_R < Real.pi / 6 := by
          have h1 : thIv.2 < (ivDivNat PI_IV 6).1 := by decide +kernel
          have hpi := (inIv_divNat pi_in_PI_IV (by decide : 0 < 6)).1
          have hR : (thIv.2 : ℝ) / (ONE : ℝ) < ((ivDivNat PI_IV 6).1 : ℝ) / (ONE : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hO1]; exact_mod_cast h1
          have h6 : Real.pi / ((6 : Nat) : ℝ) = Real.pi / 6 := by push_cast; rfl
          rw [h6] at hpi; linarith only [inIv_th.2, hR, hpi]
        have hcos : Real.cos (Real.pi / 6 + th_R) ≤ Real.cos (Real.pi / 6 + s1) :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨by linarith only [hs1.1, hth_lt], by linarith only [hs1.2, hth_lt, Real.pi_pos]⟩
            ⟨by linarith only [th_R_pos, Real.pi_pos], by linarith only [hth_lt, Real.pi_pos]⟩
            (by linarith only [hs1.2])
        have hL_eq : ∀ x : ℝ, dot2 (L_real x) uDC_R = (2 / Real.sqrt 3) * (-(1 / 2) + Real.cos (Real.pi / 6 + x)) - 1 / (2 * Real.sqrt 3) := by
          intro x; unfold dot2 L_real uDC_R; dsimp only
          rw [show -(Real.pi / 6) - x = -(Real.pi / 6 + x) by ring, Real.cos_neg]
          have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs3ne]; ring_nf; rw [hs3]; ring
        rw [hL_eq th_R, hL_eq s1]
        have hs3p : 0 < 2 / Real.sqrt 3 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
        nlinarith only [hcos, hs3p]
      have hsp : X_real s1 t1 - Lth_R = (X_real s1 t1 - L_real s1) + (L_real s1 - L_real th_R) := by unfold Lth_R; ring
      rw [hsp, dot2_add_left, dot2_sub_left (L_real s1)]; linarith only [hf, hL_ge]
    have hu_sq : ‖uDC_R‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; unfold uDC_R; dsimp only
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith only [hs3]
    have hsq_gt : 1 < ‖X_real s1 t1 - qG‖ ^ 2 := by
      have hsp : X_real s1 t1 - qG = (X_real s1 t1 - Lth_R) + α • uDC_R := by rw [hq_eq]; ring
      rw [hsp, norm_add_sq_dot2, dot2_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_sq, mul_one]
      nlinarith only [hp1_Lth, hdot_nn, hα_pos]
    have hdist : ‖X_real s1 t1 - qG‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hp1O qG hqGO
    nlinarith only [hsq_gt, hdist, norm_nonneg (X_real s1 t1 - qG)]
  have hFp_le : supportFn O nFp_R ≤ 1 / 2 := by
    have hCp_ge : 1 / 2 ≤ dot2 nCp_R qG := by
      have hL_Cp : dot2 nCp_R Lth_R = 1 / 2 := by
        rw [Lth_eq_CpCD]
        exact (lineInterReal_eq (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast uc_cr_nCD_nCp) hO1)
          (inIv_v2Cross inVec2_nCD inVec2_nCp).1))).2
      have hq_ray : qG - Lth_R = (dot2 uDC_R (qG - Lth_R)) • uDC_R := by
        have hperp : dot2 nCD_R (qG - Lth_R) = 0 := by rw [dot2_sub_right, hqG_CD]; unfold Lth_R; rw [L_real_on_CD th_R, sub_self]
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hc' : Real.cos (-Real.pi / 3) = 1 / 2 := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
        have hsi' : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]
        unfold dot2 nCD_R unitVec at hperp; rw [hc', hsi'] at hperp; simp only [Complex.sub_re, Complex.sub_im] at hperp
        apply Complex.ext
        · simp only [Complex.smul_re, smul_eq_mul, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
          linear_combination (1 / 2) * hperp - ((qG.re - Lth_R.re) / 4) * hs3
        · simp only [Complex.smul_im, smul_eq_mul, dot2, uDC_R, Complex.sub_re, Complex.sub_im]
          linear_combination -(Real.sqrt 3 / 2) * hperp - ((qG.im - Lth_R.im) / 4) * hs3
      have hdot_p : 0 < dot2 nCp_R uDC_R :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast uc_dot_nCp_uDC) hO1) (inIv_v2Dot inVec2_nCp inVec2_uDC).1
      have hdiff : dot2 nCp_R qG - 1 / 2 = dot2 uDC_R (qG - Lth_R) * dot2 nCp_R uDC_R := by
        rw [← hL_Cp, ← dot2_sub_right]; conv_lhs => rw [hq_ray]
        exact dot2_smul_right _ _ _
      have hnn : 0 ≤ dot2 uDC_R (qG - Lth_R) := by rw [dot2_sub_right]; linarith only [hqG_ge_Lth]
      nlinarith only [hdiff, hnn, hdot_p]
    have hneg : nFp_R = -nCp_R := by
      unfold nFp_R nCp_R
      rw [show degToRad 742253 5000 = degToRad (-157747) 5000 + Real.pi by unfold degToRad; ring, unitVec_add_pi]
    have hcw : supportFn O nCp_R + supportFn O (-nCp_R) = 1 := hO.constant_width (norm_unitVec (degToRad (-157747) 5000))
    have hsup := le_trans hCp_ge (hO.dot2_le_supportFn _ hqGO)
    rw [hneg]; linarith only [hcw, hsup]
  have hrefl_sub : refl60 '' O ⊆ slantedPal σ_rad := by
    rw [slantedPal_iff_cuts]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      have h := reflIso_regHex_pres 2 (hOhex hp)
      rwa [show ((2 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 3 by push_cast; ring] at h
    · rintro _ ⟨p, hp, rfl⟩
      unfold nC_R refl60; rw [dot2_unitVec_reflIso]
      rw [show 2 * (Real.pi / 3) - degToRad (-142253) 5000 = degToRad 742253 5000 by unfold degToRad; ring]
      exact le_trans (hO.dot2_le_supportFn _ hp) hFp_le
    · rintro _ ⟨p, hp, rfl⟩
      unfold nE_R refl60; rw [dot2_unitVec_reflIso]
      rw [unitVec_eq_of_sub_int_mul_two_pi 1 (by unfold degToRad; push_cast; ring : 2 * (Real.pi / 3) - degToRad (-742253) 5000 - degToRad (-457747) 5000 = (1 : ℤ) * (2 * Real.pi))]
      exact le_trans (hO.dot2_le_supportFn _ hp) hDp_le
  have hrefl_noEH : ∀ z ∈ refl60 '' O, z ∉ E_H := by
    rintro _ ⟨p, hp, rfl⟩ hwEH
    have hwE0 : 1 / 2 < dot2 nE0_R (refl60 p) :=
      (inEH_orbiform_props (hO.image_isometry (reflIso (Real.pi / 3))) hrefl_sub ⟨p, hp, rfl⟩ hwEH).2.1
    have hp_im : p.im < -(1 / 2 : ℝ) := by
      have h1 : dot2 nE0_R (refl60 p) = -p.im := by
        unfold nE0_R refl60; rw [dot2_unitVec_reflIso]
        rw [unitVec_eq_of_sub_int_mul_two_pi 1 (by push_cast; ring : 2 * (Real.pi / 3) - (-5 * Real.pi / 6) - (-Real.pi / 2) = (1 : ℤ) * (2 * Real.pi))]
        unfold dot2 unitVec; dsimp only
        rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      linarith only [hwE0, h1]
    have hdist : ‖X_real s1 t1 - p‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hp1O p hp
    have him_le : (X_real s1 t1).im - p.im ≤ ‖X_real s1 t1 - p‖ :=
      le_trans (le_abs_self _) (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (X_real s1 t1 - p))
    linarith only [hp1_im, hp_im, hdist, him_le]
  have hex_L : ∃ s ∈ Icc (-th_R) th_R, L_real s ∈ O := by
    have hqG_le_G : dot2 uDC_R qG ≤ dot2 uDC_R G_R := by
      have h1 : dot2 uDC_R (D1_R - G_R) ≤ 0 := by
        unfold G_R; rw [show D1_R - (D1_R + tG_R • uDC_R) = (-tG_R) • uDC_R by module, dot2_smul_right, dot2_self]
        have htG_p : 0 < tG_R := by
          have hp : tGIv.1 > 0 := by decide +kernel
          linarith only [inIv_tG.1, div_pos (by exact_mod_cast hp : (0 : ℝ) < (tGIv.1 : ℝ)) hO1]
        nlinarith only [htG_p, sq_nonneg ‖uDC_R‖]
      have h2 : dot2 uDC_R qG - dot2 uDC_R G_R = tG * dot2 uDC_R (D1_R - G_R) := by
        rw [hqG_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_sub_right]; ring
      nlinarith only [h2, htG.1, h1]
    have hL_cont : Continuous (fun s => dot2 uDC_R (L_real s)) := by
      unfold dot2 L_real; dsimp only; fun_prop
    obtain ⟨s, hs, hs_eq⟩ : ∃ s ∈ Icc (-th_R) th_R, dot2 uDC_R (L_real s) = dot2 uDC_R qG :=
      intermediate_value_Icc' (by linarith only [th_R_pos]) hL_cont.continuousOn
        ⟨hqG_ge_Lth, by rw [L_real_neg_th_eq_G]; exact hqG_le_G⟩
    have hLq : L_real s = qG := by
      set d := L_real s - qG
      have h1 : dot2 nCD_R d = 0 := by rw [dot2_sub_right, L_real_on_CD s, hqG_CD, sub_self]
      have h2 : dot2 uDC_R d = 0 := by rw [dot2_sub_right, hs_eq, sub_self]
      have hdet : cross2 nCD_R uDC_R ≠ 0 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        unfold cross2 nCD_R uDC_R unitVec
        rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
        nlinarith only [hs3]
      unfold dot2 at h1 h2
      have hdx : cross2 nCD_R uDC_R * d.re = 0 := by unfold cross2; linear_combination uDC_R.im * h1 - nCD_R.im * h2
      have hdy : cross2 nCD_R uDC_R * d.im = 0 := by unfold cross2; linear_combination -uDC_R.re * h1 + nCD_R.re * h2
      have hd0 : d = 0 := Complex.ext ((mul_eq_zero.mp hdx).resolve_left hdet) ((mul_eq_zero.mp hdy).resolve_left hdet)
      linear_combination hd0
    exact ⟨s, hs, hLq ▸ hqGO⟩
  have hex_N : ∃ t ∈ Icc (-tau_R) tau_R, N_real t ∈ O := by
    have hE3_DE : dot2 nDE_R E3_R = 1 / 2 := (lineInterReal_eq (by
      have hn : (v2Cross nDEIv nEIv).2 < 0 := by decide +kernel
      have hR : ((v2Cross nDEIv nEIv).2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hO1
      linarith only [(inIv_v2Cross inVec2_nDE inVec2_nE).2, hR])).1
    have hqE_DE : dot2 nDE_R qE = 1 / 2 := by
      rw [hqE_eq, dot2_add_right, dot2_smul_right, dot2_smul_right, hE3_DE, D1_on_CD_DE.2]; ring
    have hM_DE : dot2 nDE_R Mmid_R = 1 / 2 := by
      have hE1_DE : dot2 nDE_R E1_R = 1 / 2 := by
        unfold dot2 nDE_R E1_R unitVec
        rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp [hs3]; ring
      unfold Mmid_R; rw [show (D1_R + E1_R) / 2 = (1 / 2 : ℝ) • (D1_R + E1_R) by apply Complex.ext <;> simp [Complex.real_smul] <;> ring,
        dot2_smul_right, dot2_add_right, D1_on_CD_DE.2, hE1_DE]; ring
    set t : ℝ := dot2 (qE - Mmid_R) uME_R
    have hqE_N : N_real t = qE := by
      have hperp : dot2 nDE_R (qE - Mmid_R) = 0 := by rw [dot2_sub_right, hqE_DE, hM_DE, sub_self]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc' : Real.cos (-2 * Real.pi / 3) = -(1 / 2) := by
        rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
      have hsi' : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        rw [show -2 * Real.pi / 3 = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
      unfold dot2 nDE_R unitVec at hperp; rw [hc', hsi'] at hperp; simp only [Complex.sub_re, Complex.sub_im] at hperp
      unfold N_real; apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, t, dot2, uME_R, Complex.sub_re, Complex.sub_im]
        linear_combination (1 / 2) * hperp + ((qE.re - Mmid_R.re) / 4) * hs3
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, t, dot2, uME_R, Complex.sub_re, Complex.sub_im]
        linear_combination (Real.sqrt 3 / 2) * hperp + ((qE.im - Mmid_R.im) / 4) * hs3
    have ht_le : t ≤ tau_R := by
      have hD1_uME : dot2 (D1_R - E3_R) uME_R ≤ 0 :=
        (lt_of_le_of_lt (inIv_v2Dot (inVec2_sub inVec2_D1 inVec2_E3) inVec2_uME).2
          (div_neg_of_neg_of_pos (by exact_mod_cast uc_D1E3_uME_neg) hO1)).le
      have hsp : qE - Mmid_R = (E3_R - Mmid_R) + tE • (D1_R - E3_R) := by rw [hqE_eq]; module
      dsimp only [t]; unfold tau_R; rw [hsp, dot2_add_left, dot2_smul_left]; nlinarith only [htE.1, hD1_uME]
    have ht_ge : -tau_R ≤ t := by
      have hDp_qE : dot2 nDp_R qE ≤ 1 / 2 := le_trans (hO.dot2_le_supportFn _ hqEO) hDp_le
      have hDp_N : dot2 nDp_R (N_real (-tau_R)) = 1 / 2 := by
        rw [N_neg_tau_eq_DpDE]
        exact (lineInterReal_eq (ne_of_gt (lt_of_lt_of_le (div_pos (by exact_mod_cast uc_cr_nDE_nDp) hO1)
          (inIv_v2Cross inVec2_nDE inVec2_nDp).1))).2
      have hneg_uME : dot2 nDp_R uME_R < 0 :=
        lt_of_le_of_lt (inIv_v2Dot inVec2_nDp inVec2_uME).2 (div_neg_of_neg_of_pos (by exact_mod_cast uc_dot_nDp_uME) hO1)
      have hdiff : dot2 nDp_R qE - 1 / 2 = (t - (-tau_R)) * dot2 nDp_R uME_R := by
        rw [← hqE_N, ← hDp_N, ← dot2_sub_right]
        have hsp : N_real t - N_real (-tau_R) = (t - (-tau_R)) • uME_R := by unfold N_real; simp only [sub_smul]; abel
        rw [hsp, dot2_smul_right]
      nlinarith only [hDp_qE, hneg_uME, hdiff]
    exact ⟨t, ⟨ht_ge, ht_le⟩, hqE_N ▸ hqEO⟩
  exact ⟨hDp_le, hFp_le, hrefl_sub, hrefl_noEH, hex_L, hex_N⟩


private lemma inBoxHull_convex4 {p c0 c1 c2 c3 : Plane} {b0 b1 b2 b3 : Vec2Iv} {w0 w1 w2 w3 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hsum : w0 + w1 + w2 + w3 = 1)
    (hp : p = w0 • c0 + w1 • c1 + w2 • c2 + w3 • c3)
    (hc0 : inVec2 c0 b0) (hc1 : inVec2 c1 b1) (hc2 : inVec2 c2 b2) (hc3 : inVec2 c3 b3) :
    InBoxHull p [b0, b1, b2, b3] := by
  refine ⟨List.cons_ne_nil _ _, fun u uIv hu => ?_⟩
  have hd0 := inIv_v2Dot hc0 hu; rw [dot2_comm] at hd0
  have hd1 := inIv_v2Dot hc1 hu; rw [dot2_comm] at hd1
  have hd2 := inIv_v2Dot hc2 hu; rw [dot2_comm] at hd2
  have hd3 := inIv_v2Dot hc3 hu; rw [dot2_comm] at hd3
  have hdp : dot2 u p = w0 * dot2 u c0 + w1 * dot2 u c1 + w2 * dot2 u c2 + w3 * dot2 u c3 := by
    rw [hp, dot2_add_right, dot2_add_right, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_smul_right, dot2_smul_right]
  have hmin : min (min (dot2 u c0) (dot2 u c1)) (min (dot2 u c2) (dot2 u c3)) ≤ dot2 u p := by
    set m := min (min (dot2 u c0) (dot2 u c1)) (min (dot2 u c2) (dot2 u c3))
    have h0 : m ≤ dot2 u c0 := le_trans (min_le_left _ _) (min_le_left _ _)
    have h1 : m ≤ dot2 u c1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : m ≤ dot2 u c2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h3 : m ≤ dot2 u c3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have : m = (w0 + w1 + w2 + w3) * m := by rw [hsum, one_mul]
    nlinarith only [hdp, this, hw0, hw1, hw2, hw3, h0, h1, h2, h3]
  have hmax : dot2 u p ≤ max (max (dot2 u c0) (dot2 u c1)) (max (dot2 u c2) (dot2 u c3)) := by
    set M := max (max (dot2 u c0) (dot2 u c1)) (max (dot2 u c2) (dot2 u c3))
    have h0 : dot2 u c0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h1 : dot2 u c1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : dot2 u c2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : dot2 u c3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have : M = (w0 + w1 + w2 + w3) * M := by rw [hsum, one_mul]
    nlinarith only [hdp, this, hw0, hw1, hw2, hw3, h0, h1, h2, h3]
  constructor
  · rcases min_choice (min (dot2 u c0) (dot2 u c1)) (min (dot2 u c2) (dot2 u c3)) with hA | hB
    · rw [hA] at hmin
      rcases min_choice (dot2 u c0) (dot2 u c1) with h0 | h1
      · exact ⟨b0, by simp, le_trans hd0.1 (h0 ▸ hmin)⟩
      · exact ⟨b1, by simp, le_trans hd1.1 (h1 ▸ hmin)⟩
    · rw [hB] at hmin
      rcases min_choice (dot2 u c2) (dot2 u c3) with h2 | h3
      · exact ⟨b2, by simp, le_trans hd2.1 (h2 ▸ hmin)⟩
      · exact ⟨b3, by simp, le_trans hd3.1 (h3 ▸ hmin)⟩
  · rcases max_choice (max (dot2 u c0) (dot2 u c1)) (max (dot2 u c2) (dot2 u c3)) with hA | hB
    · rw [hA] at hmax
      rcases max_choice (dot2 u c0) (dot2 u c1) with h0 | h1
      · exact ⟨b0, by simp, le_trans (h0 ▸ hmax) hd0.2⟩
      · exact ⟨b1, by simp, le_trans (h1 ▸ hmax) hd1.2⟩
    · rw [hB] at hmax
      rcases max_choice (dot2 u c2) (dot2 u c3) with h2 | h3
      · exact ⟨b2, by simp, le_trans (h2 ▸ hmax) hd2.2⟩
      · exact ⟨b3, by simp, le_trans (h3 ▸ hmax) hd3.2⟩

private lemma strip_decomp {st : StripBox} {s t : ℝ} (hst : inStripReal st s t) :
    ∃ (a b : ℝ), a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      let u0 : ℝ := (st.2.2.1.1 : ℝ) / (ONE : ℝ); let u1 : ℝ := (st.2.2.1.2 : ℝ) / (ONE : ℝ)
      let v0 : ℝ := (st.2.2.2.1 : ℝ) / (ONE : ℝ); let v1 : ℝ := (st.2.2.2.2 : ℝ) / (ONE : ℝ)
      X_real s t = ((1 - a) * (1 - b)) • (u0 • uAlong_R + v0 • nStar_R) +
                   ((1 - a) * b) • (u0 • uAlong_R + v1 • nStar_R) +
                   (a * (1 - b)) • (u1 • uAlong_R + v0 • nStar_R) +
                   (a * b) • (u1 • uAlong_R + v1 • nStar_R) := by
  set u := dot2 uAlong_R (X_real s t); set v := dot2 nStar_R (X_real s t)
  have horth : X_real s t = u • uAlong_R + v • nStar_R := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, u, v, dot2, uAlong_R, nStar_R]; ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, u, v, dot2, uAlong_R, nStar_R]; ring
  set u0 : ℝ := (st.2.2.1.1 : ℝ) / (ONE : ℝ); set u1 : ℝ := (st.2.2.1.2 : ℝ) / (ONE : ℝ)
  set v0 : ℝ := (st.2.2.2.1 : ℝ) / (ONE : ℝ); set v1 : ℝ := (st.2.2.2.2 : ℝ) / (ONE : ℝ)
  have hu := hst.2.2.1; have hv := hst.2.2.2
  have hex_a : ∃ a ∈ Icc (0 : ℝ) 1, u = (1 - a) * u0 + a * u1 := by
    by_cases heq : u0 = u1
    · exact ⟨0, ⟨le_refl _, zero_le_one⟩, by linarith only [hu.1, hu.2, heq]⟩
    · have hlt : u0 < u1 := lt_of_le_of_ne (le_trans hu.1 hu.2) heq
      set a := (u - u0) / (u1 - u0)
      exact ⟨a, ⟨div_nonneg (by linarith only [hu.1]) (by linarith only [hlt]),
        (div_le_one (by linarith only [hlt])).mpr (by linarith only [hu.2])⟩,
        by dsimp only [a]; field_simp [(by linarith only [hlt] : u1 - u0 ≠ 0)]; ring⟩
  have hex_b : ∃ b ∈ Icc (0 : ℝ) 1, v = (1 - b) * v0 + b * v1 := by
    by_cases heq : v0 = v1
    · exact ⟨0, ⟨le_refl _, zero_le_one⟩, by linarith only [hv.1, hv.2, heq]⟩
    · have hlt : v0 < v1 := lt_of_le_of_ne (le_trans hv.1 hv.2) heq
      set b := (v - v0) / (v1 - v0)
      exact ⟨b, ⟨div_nonneg (by linarith only [hv.1]) (by linarith only [hlt]),
        (div_le_one (by linarith only [hlt])).mpr (by linarith only [hv.2])⟩,
        by dsimp only [b]; field_simp [(by linarith only [hlt] : v1 - v0 ≠ 0)]; ring⟩
  obtain ⟨a, ha, hu_eq⟩ := hex_a; obtain ⟨b, hb, hv_eq⟩ := hex_b
  refine ⟨a, b, ha, hb, ?_⟩
  rw [horth, hu_eq, hv_eq]
  apply Complex.ext <;> (simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring)

private lemma stripCorner_inVec2 (iu iv : Int) :
    inVec2 (((iu : ℝ) / (ONE : ℝ)) • uAlong_R + ((iv : ℝ) / (ONE : ℝ)) • nStar_R)
      (v2Add (v2Scale (iu, iu) UALONG_IV) (v2Scale (iv, iv) NSTAR_IV)) :=
  inVec2_add
    (by simpa [Complex.real_smul] using inVec2_scale (c := (iu : ℝ) / (ONE : ℝ)) (ic := (iu, iu)) ⟨le_refl _, le_refl _⟩ inVec2_uAlong)
    (by simpa [Complex.real_smul] using inVec2_scale (c := (iv : ℝ) / (ONE : ℝ)) (ic := (iv, iv)) ⟨le_refl _, le_refl _⟩ inVec2_nStar)

private lemma inBoxHull_strip {st : StripBox} {s t : ℝ} (hst : inStripReal st s t) :
    InBoxHull (X_real s t) (stripCorners st) := by
  obtain ⟨a, b, ha, hb, hp⟩ := strip_decomp hst
  unfold stripCorners
  exact inBoxHull_convex4
    (by nlinarith only [ha.1, ha.2, hb.1, hb.2]) (by nlinarith only [ha.1, ha.2, hb.1, hb.2])
    (by nlinarith only [ha.1, ha.2, hb.1, hb.2]) (by nlinarith only [ha.1, ha.2, hb.1, hb.2])
    (by ring) hp (stripCorner_inVec2 _ _) (stripCorner_inVec2 _ _) (stripCorner_inVec2 _ _) (stripCorner_inVec2 _ _)

private lemma inBoxHull_strip_refl60 {st : StripBox} {s t : ℝ} (hst : inStripReal st s t) :
    InBoxHull (refl60 (X_real s t)) ((stripCorners st).map v2Refl60) := by
  obtain ⟨a, b, ha, hb, hp⟩ := strip_decomp hst
  have hpr : refl60 (X_real s t) =
      ((1 - a) * (1 - b)) • refl60 (((st.2.2.1.1 : ℝ) / (ONE : ℝ)) • uAlong_R + ((st.2.2.2.1 : ℝ) / (ONE : ℝ)) • nStar_R) +
      ((1 - a) * b) • refl60 (((st.2.2.1.1 : ℝ) / (ONE : ℝ)) • uAlong_R + ((st.2.2.2.2 : ℝ) / (ONE : ℝ)) • nStar_R) +
      (a * (1 - b)) • refl60 (((st.2.2.1.2 : ℝ) / (ONE : ℝ)) • uAlong_R + ((st.2.2.2.1 : ℝ) / (ONE : ℝ)) • nStar_R) +
      (a * b) • refl60 (((st.2.2.1.2 : ℝ) / (ONE : ℝ)) • uAlong_R + ((st.2.2.2.2 : ℝ) / (ONE : ℝ)) • nStar_R) := by
    rw [hp]; simp only [refl60_add, refl60_smul]
  unfold stripCorners; simp only [List.map_cons, List.map_nil]
  exact inBoxHull_convex4
    (by nlinarith only [ha.1, ha.2, hb.1, hb.2]) (by nlinarith only [ha.1, ha.2, hb.1, hb.2])
    (by nlinarith only [ha.1, ha.2, hb.1, hb.2]) (by nlinarith only [ha.1, ha.2, hb.1, hb.2])
    (by ring) hpr
    (inVec2_v2Refl60 (stripCorner_inVec2 _ _)) (inVec2_v2Refl60 (stripCorner_inVec2 _ _))
    (inVec2_v2Refl60 (stripCorner_inVec2 _ _)) (inVec2_v2Refl60 (stripCorner_inVec2 _ _))

private lemma inBoxHull_pair {p a b : Plane} {aIv bIv : Vec2Iv}
    (ha : inVec2 a aIv) (hb : inVec2 b bIv) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p = (1 - t) • a + t • b) : InBoxHull p [aIv, bIv] :=
  inBoxHull_seg ht.1 ht.2 hp ha hb

theorem double_entry_stage3_stage4 {O : Set Plane} (hO : IsOrbiform O)
    (hOS : O ⊆ slantedPal σ_rad) (hOEH : ∀ z ∈ O, z ∉ E_H)
    (hA1 : ∃ z ∈ O, inAHstar_pt z) (hA2 : ∃ z ∈ refl60 '' O, inAHstar_pt z)
    (hTab : ∀ e ∈ ANG_TABLE,
      0 < e.1.2 ∧ inVec2 (unitVec (degToRad e.1.1 e.1.2)) e.2.1 ∧
      (∀ z ∈ exactPolySet S_POLY_PLANES,
        dot2 (unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.1 : ℝ) / (ONE : ℝ) ∧
        dot2 (-unitVec (degToRad e.1.1 e.1.2)) z ≤ (e.2.2.1.2 : ℝ) / (ONE : ℝ)))
    (hS3 : ∀ s t : ℝ, 0 ≤ s → s ≤ th_R → t ∈ Icc (-tau_R) tau_R →
      inAHstar_st s t → inAHstar_st (-s) (-t) →
      ∃ iP iN : Nat, iP < 11 ∧ 11 ≤ iN ∧ iN < 22 ∧
        ∃ stP stN : StripBox, STRIPS_DATA[iP]? = some stP ∧ STRIPS_DATA[iN]? = some stN ∧
          inStripReal stP s t ∧ inStripReal stN (-s) (-t))
    (hFeas : checkFeasiblePairs63 STRIPS_DATA COVERED_PAIRS_63 = true)
    (hS4 : ∀ pr ∈ COVERED_PAIRS_63, ∃ pc : PairCert,
      pc.1 = pr.1 ∧ pc.2.1 = pr.2 ∧
      let segs := pc.2.2.2.2.1;
      -(Int.ofNat segs.1.2) ≤ 2 * segs.1.1 ∧ 2 * segs.2.1.1 ≤ Int.ofNat segs.2.1.2 ∧
      -(Int.ofNat segs.2.2.2.2.1.2) ≤ 2 * segs.2.2.2.2.1.1 ∧ 2 * segs.2.2.2.2.2.1 ≤ Int.ofNat segs.2.2.2.2.2.2 ∧
      checkStage4Pair ANG_TABLE GAMMA_STAR_CHORDS STRIPS_DATA pc = true) :
    ∃ g : Plane ≃ᵢ Plane,
      g '' O ⊆ slantedPal σ_rad ∧
      (∀ z ∈ g '' O, z ∉ E_H) ∧
      ∀ ch ∈ GAMMA_STAR_CHORDS,
        ∃ (u : Plane) (ub : ℝ), 0 < u.im ∧
          supportFn (g '' O) u ≤ ub ∧
          ∀ qa qb : Plane, inVec2 qa ch.1 → inVec2 qb ch.2.1 →
            ub < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) := by
  have hO1 := one_pos_R
  have hGamma_nn : ∀ ch ∈ GAMMA_STAR_CHORDS, 0 ≤ ch.2.2 := by
    have h : GAMMA_STAR_CHORDS.all (fun ch => decide (0 ≤ ch.2.2)) = true := by decide +kernel
    intro ch hch; simpa using List.all_eq_true.mp h ch hch
  have hL_comb : ∀ {a b u : ℝ}, -(1 / 2 : ℝ) ≤ a → a ≤ u → u ≤ b → b ≤ 1 / 2 →
      ∃ lam ∈ Icc (0 : ℝ) 1, L_real u = (1 - lam) • L_real a + lam • L_real b := by
    intro a b u ha_lo hau hub hb_hi
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcos_dec : ∀ x y : ℝ, -(1 / 2 : ℝ) ≤ x → x ≤ y → y ≤ 1 / 2 → (L_real y).re ≤ (L_real x).re := by
      intro x y hx hxy hy
      unfold L_real; dsimp only
      have h1 : Real.cos (-(Real.pi / 6) - x) = Real.cos (Real.pi / 6 + x) := by rw [← Real.cos_neg]; congr 1; ring
      have h2 : Real.cos (-(Real.pi / 6) - y) = Real.cos (Real.pi / 6 + y) := by rw [← Real.cos_neg]; congr 1; ring
      rw [h1, h2]
      have hanti := Real.strictAntiOn_cos.antitoneOn
        (show Real.pi / 6 + x ∈ Icc 0 Real.pi by constructor <;> linarith only [hx, hxy, hy, hpi3])
        (show Real.pi / 6 + y ∈ Icc 0 Real.pi by constructor <;> linarith only [hx, hxy, hy, hpi3])
        (by linarith only [hxy])
      linarith only [hanti]
    have hx1 : (L_real b).re ≤ (L_real u).re := hcos_dec u b (le_trans ha_lo hau) hub hb_hi
    have hx2 : (L_real u).re ≤ (L_real a).re := hcos_dec a u ha_lo hau (le_trans hub hb_hi)
    by_cases heq : (L_real a).re = (L_real b).re
    · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      have hx_eq : (L_real u).re = (L_real a).re := by linarith only [hx1, hx2, heq]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      unfold L_real at hx_eq ⊢; dsimp only at hx_eq ⊢
      have hce : Real.cos (-(Real.pi / 6) - u) = Real.cos (-(Real.pi / 6) - a) := by linarith only [hx_eq]
      apply Complex.ext <;> simp [hce]
    · have hlt : (L_real b).re < (L_real a).re := lt_of_le_of_ne (le_trans hx1 hx2) (Ne.symm heq)
      set lam : ℝ := ((L_real a).re - (L_real u).re) / ((L_real a).re - (L_real b).re)
      refine ⟨lam, ⟨div_nonneg (by linarith only [hx2]) (by linarith only [hlt]),
         (div_le_one (by linarith only [hlt])).mpr (by linarith only [hx1])⟩, ?_⟩
      have hden : (L_real a).re - (L_real b).re ≠ 0 := by linarith only [hlt]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, lam]; field_simp [hden]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, lam]
        have h1 : (L_real u).im = ((L_real u).re - 1) / Real.sqrt 3 := rfl
        have h2 : (L_real a).im = ((L_real a).re - 1) / Real.sqrt 3 := rfl
        have h3 : (L_real b).im = ((L_real b).re - 1) / Real.sqrt 3 := rfl
        rw [h1, h2, h3]; field_simp [hden]; ring
  have hrun_pair : ∀ (O' : Set Plane) (gPre : Plane ≃ᵢ Plane),
      O' = gPre '' O →
      O' ⊆ slantedPal σ_rad →
      (∀ z ∈ O', z ∉ E_H) →
      ∀ (s1 t1 s2 t2 s sp t : ℝ),
        s1 ∈ Icc (-th_R) th_R → t1 ∈ Icc (-tau_R) tau_R →
        s2 ∈ Icc (-th_R) th_R → t2 ∈ Icc (-tau_R) tau_R →
        s ∈ Icc (-th_R) th_R → sp ∈ Icc (-th_R) th_R → t ∈ Icc (-tau_R) tau_R →
        X_real s1 t1 ∈ O' → refl60 (X_real s2 t2) ∈ O' →
        L_real s ∈ O' → N_real t ∈ O' → refl60 (L_real (-sp)) ∈ O' →
        (-s2 ≤ s ∧ s ≤ s1) → (t1 ≤ t ∧ t ≤ -t2) → (-s1 ≤ -sp ∧ -sp ≤ s2) →
        supportFn O' nDp_R ≤ 1 / 2 → supportFn O' nFp_R ≤ 1 / 2 →
        ∀ (i1 i2 : Nat) (st1 st2 : StripBox),
          (i1, i2) ∈ COVERED_PAIRS_63 →
          STRIPS_DATA[i1]? = some st1 → STRIPS_DATA[i2]? = some st2 →
          inStripReal st1 s1 t1 → inStripReal st2 s2 t2 →
          ∃ g : Plane ≃ᵢ Plane,
            g '' O ⊆ slantedPal σ_rad ∧
            (∀ z ∈ g '' O, z ∉ E_H) ∧
            ∀ ch ∈ GAMMA_STAR_CHORDS,
              ∃ (u : Plane) (ub : ℝ), 0 < u.im ∧
                supportFn (g '' O) u ≤ ub ∧
                ∀ qa qb : Plane, inVec2 qa ch.1 → inVec2 qb ch.2.1 →
                  ub < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) := by
    intro O' gPre hO'eq hO'S _ s1 t1 s2 t2 s sp t hs1 ht1 hs2 ht2 hs hsp ht
      hp1 hq2 hL_mem hN_mem hK_mem hs_bd ht_bd hsp_bd hDp' hFp' i1 i2 st1 st2 hcov hst1 hst2 hin1 hin2
    have hO' : IsOrbiform O' := hO'eq ▸ hO.image_isometry gPre
    have hO'hex : O' ⊆ regHex := (slantedPal_iff_cuts.mp hO'S).1
    have hO'Spoly : O' ⊆ exactPolySet S_POLY_PLANES := hO'.subset_S_poly hO'S
    obtain ⟨pc, hpc1, hpc2, hsa_lo_i, hsb_hi_i, hka_lo_i, hkb_hi_i, hpc_ok⟩ := hS4 (i1, i2) hcov
    have hres := checkStage4Pair_sound hO' hO'hex hO'Spoly hTab hDp' hFp' hGamma_nn hpc_ok (by
      dsimp only
      intro st1' st2' h1' h2' hsa hsb hta htb hka hkb h1s h2s h1t h2t h1k h2k hLa hLb hKa hKb pts hpts
      rw [hpc1] at h1'; rw [hpc2] at h2'
      have heq1 : st1' = st1 := Option.some.inj (h1'.symm.trans hst1)
      have heq2 : st2' = st2 := Option.some.inj (h2'.symm.trans hst2)
      subst st1'; subst st2'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpts
      rcases hpts with rfl | rfl | rfl | rfl | rfl
      · exact ⟨X_real s1 t1, hp1, inBoxHull_strip hin1⟩
      · exact ⟨refl60 (X_real s2 t2), hq2, inBoxHull_strip_refl60 hin2⟩
      · set saR : ℝ := ((pc.2.2.2.2.1.1.1 : ℝ) / (pc.2.2.2.2.1.1.2 : ℝ))
        set sbR : ℝ := ((pc.2.2.2.2.1.2.1.1 : ℝ) / (pc.2.2.2.2.1.2.1.2 : ℝ))
        have hsa_lo : -(1 / 2 : ℝ) ≤ saR := by
          have hd : (0 : ℝ) < (pc.2.2.2.2.1.1.2 : ℝ) := Nat.cast_pos.mpr hsa
          dsimp only [saR]; rw [le_div_iff₀ hd]
          have hR : -((pc.2.2.2.2.1.1.2 : ℝ)) ≤ 2 * (pc.2.2.2.2.1.1.1 : ℝ) := by exact_mod_cast hsa_lo_i
          linarith only [hR]
        have hsb_hi : sbR ≤ 1 / 2 := by
          have hd : (0 : ℝ) < (pc.2.2.2.2.1.2.1.2 : ℝ) := Nat.cast_pos.mpr hsb
          dsimp only [sbR]; rw [div_le_iff₀ hd]
          have hR : 2 * (pc.2.2.2.2.1.2.1.1 : ℝ) ≤ (pc.2.2.2.2.1.2.1.2 : ℝ) := by exact_mod_cast hsb_hi_i
          linarith only [hR]
        have hsa_le : saR ≤ s := by
          have hin_a := inIv_rat pc.2.2.2.2.1.1.1 hsa
          rcases h1s with h | h
          · have hR : ((ivRat pc.2.2.2.2.1.1.1 pc.2.2.2.2.1.1.2).2 : ℝ) / (ONE : ℝ) ≤ ((-st2.1.2 : Int) : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            have hneg : ((-st2.1.2 : Int) : ℝ) / (ONE : ℝ) = -((st2.1.2 : ℝ) / (ONE : ℝ)) := by push_cast; ring
            linarith only [hin_a.2, hR, hneg, hin2.1.2, hs_bd.1]
          · have hR : ((ivRat pc.2.2.2.2.1.1.1 pc.2.2.2.2.1.1.2).2 : ℝ) / (ONE : ℝ) ≤ ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            have hneg : ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) := by push_cast; ring
            linarith only [hin_a.2, hR, hneg, inIv_th.2, hs.1]
        have hsb_ge : s ≤ sbR := by
          have hin_b := inIv_rat pc.2.2.2.2.1.2.1.1 hsb
          rcases h2s with h | h
          · have hR : (st1.1.2 : ℝ) / (ONE : ℝ) ≤ ((ivRat pc.2.2.2.2.1.2.1.1 pc.2.2.2.2.1.2.1.2).1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            linarith only [hin_b.1, hR, hin1.1.2, hs_bd.2]
          · have hR : (thIv.2 : ℝ) / (ONE : ℝ) ≤ ((ivRat pc.2.2.2.2.1.2.1.1 pc.2.2.2.2.1.2.1.2).1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            linarith only [hin_b.1, hR, inIv_th.2, hs.2]
        obtain ⟨lam, hlam, heq⟩ := hL_comb hsa_lo hsa_le hsb_ge hsb_hi
        exact ⟨L_real s, hL_mem, inBoxHull_pair (inVec2_L_real (inIv_rat _ hsa) hLa) (inVec2_L_real (inIv_rat _ hsb) hLb) hlam heq⟩
      · set taR : ℝ := ((pc.2.2.2.2.1.2.2.1.1 : ℝ) / (pc.2.2.2.2.1.2.2.1.2 : ℝ))
        set tbR : ℝ := ((pc.2.2.2.2.1.2.2.2.1.1 : ℝ) / (pc.2.2.2.2.1.2.2.2.1.2 : ℝ))
        have hta_le : taR ≤ t := by
          have hin_a := inIv_rat pc.2.2.2.2.1.2.2.1.1 hta
          rcases h1t with h | h
          · have hR : ((ivRat pc.2.2.2.2.1.2.2.1.1 pc.2.2.2.2.1.2.2.1.2).2 : ℝ) / (ONE : ℝ) ≤ (st1.2.1.1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            linarith only [hin_a.2, hR, hin1.2.1.1, ht_bd.1]
          · have hR : ((ivRat pc.2.2.2.2.1.2.2.1.1 pc.2.2.2.2.1.2.2.1.2).2 : ℝ) / (ONE : ℝ) ≤ ((-tauIv.2 : Int) : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            have hneg : ((-tauIv.2 : Int) : ℝ) / (ONE : ℝ) = -((tauIv.2 : ℝ) / (ONE : ℝ)) := by push_cast; ring
            linarith only [hin_a.2, hR, hneg, inIv_tau.2, ht.1]
        have htb_ge : t ≤ tbR := by
          have hin_b := inIv_rat pc.2.2.2.2.1.2.2.2.1.1 htb
          rcases h2t with h | h
          · have hR : ((-st2.2.1.1 : Int) : ℝ) / (ONE : ℝ) ≤ ((ivRat pc.2.2.2.2.1.2.2.2.1.1 pc.2.2.2.2.1.2.2.2.1.2).1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            have hneg : ((-st2.2.1.1 : Int) : ℝ) / (ONE : ℝ) = -((st2.2.1.1 : ℝ) / (ONE : ℝ)) := by push_cast; ring
            linarith only [hin_b.1, hR, hneg, hin2.2.1.1, ht_bd.2]
          · have hR : (tauIv.2 : ℝ) / (ONE : ℝ) ≤ ((ivRat pc.2.2.2.2.1.2.2.2.1.1 pc.2.2.2.2.1.2.2.2.1.2).1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            linarith only [hin_b.1, hR, inIv_tau.2, ht.2]
        have hNa : inVec2 (N_real taR) (N_iv (ivRat pc.2.2.2.2.1.2.2.1.1 pc.2.2.2.2.1.2.2.1.2)) :=
          inVec2_N_real (inIv_rat pc.2.2.2.2.1.2.2.1.1 hta)
        have hNb : inVec2 (N_real tbR) (N_iv (ivRat pc.2.2.2.2.1.2.2.2.1.1 pc.2.2.2.2.1.2.2.2.1.2)) :=
          inVec2_N_real (inIv_rat pc.2.2.2.2.1.2.2.2.1.1 htb)
        by_cases heq : taR = tbR
        · have ht_eq : t = taR := by linarith only [hta_le, htb_ge, heq]
          exact ⟨N_real t, hN_mem, inBoxHull_pair hNa hNb ⟨le_refl _, zero_le_one⟩ (by simp [ht_eq])⟩
        · have hlt : taR < tbR := lt_of_le_of_ne (le_trans hta_le htb_ge) heq
          set lam : ℝ := (t - taR) / (tbR - taR)
          have hlam : lam ∈ Icc 0 1 :=
            ⟨div_nonneg (by linarith only [hta_le]) (by linarith only [hlt]),
             (div_le_one (by linarith only [hlt])).mpr (by linarith only [htb_ge])⟩
          have hden : tbR - taR ≠ 0 := by linarith only [hlt]
          have h1 : (1 - lam) * taR + lam * tbR = t := by dsimp only [lam]; field_simp [hden]; ring
          have hN_eq : N_real t = (1 - lam) • N_real taR + lam • N_real tbR := by
            unfold N_real
            apply Complex.ext
            · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; rw [← h1]; ring
            · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; rw [← h1]; ring
          exact ⟨N_real t, hN_mem, inBoxHull_pair hNa hNb hlam hN_eq⟩
      · set kaR : ℝ := ((pc.2.2.2.2.1.2.2.2.2.1.1 : ℝ) / (pc.2.2.2.2.1.2.2.2.2.1.2 : ℝ))
        set kbR : ℝ := ((pc.2.2.2.2.1.2.2.2.2.2.1 : ℝ) / (pc.2.2.2.2.1.2.2.2.2.2.2 : ℝ))
        have hka_lo : -(1 / 2 : ℝ) ≤ kaR := by
          have hd : (0 : ℝ) < (pc.2.2.2.2.1.2.2.2.2.1.2 : ℝ) := Nat.cast_pos.mpr hka
          dsimp only [kaR]; rw [le_div_iff₀ hd]
          have hR : -((pc.2.2.2.2.1.2.2.2.2.1.2 : ℝ)) ≤ 2 * (pc.2.2.2.2.1.2.2.2.2.1.1 : ℝ) := by exact_mod_cast hka_lo_i
          linarith only [hR]
        have hkb_hi : kbR ≤ 1 / 2 := by
          have hd : (0 : ℝ) < (pc.2.2.2.2.1.2.2.2.2.2.2 : ℝ) := Nat.cast_pos.mpr hkb
          dsimp only [kbR]; rw [div_le_iff₀ hd]
          have hR : 2 * (pc.2.2.2.2.1.2.2.2.2.2.1 : ℝ) ≤ (pc.2.2.2.2.1.2.2.2.2.2.2 : ℝ) := by exact_mod_cast hkb_hi_i
          linarith only [hR]
        have hka_le : kaR ≤ -sp := by
          have hin_a := inIv_rat pc.2.2.2.2.1.2.2.2.2.1.1 hka
          rcases h1k with h | h
          · have hR : ((ivRat pc.2.2.2.2.1.2.2.2.2.1.1 pc.2.2.2.2.1.2.2.2.2.1.2).2 : ℝ) / (ONE : ℝ) ≤ ((-st1.1.2 : Int) : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            have hneg : ((-st1.1.2 : Int) : ℝ) / (ONE : ℝ) = -((st1.1.2 : ℝ) / (ONE : ℝ)) := by push_cast; ring
            linarith only [hin_a.2, hR, hneg, hin1.1.2, hsp_bd.1]
          · have hR : ((ivRat pc.2.2.2.2.1.2.2.2.2.1.1 pc.2.2.2.2.1.2.2.2.2.1.2).2 : ℝ) / (ONE : ℝ) ≤ ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            have hneg : ((-thIv.2 : Int) : ℝ) / (ONE : ℝ) = -((thIv.2 : ℝ) / (ONE : ℝ)) := by push_cast; ring
            linarith only [hin_a.2, hR, hneg, inIv_th.2, hsp.2]
        have hkb_ge : -sp ≤ kbR := by
          have hin_b := inIv_rat pc.2.2.2.2.1.2.2.2.2.2.1 hkb
          rcases h2k with h | h
          · have hR : (st2.1.2 : ℝ) / (ONE : ℝ) ≤ ((ivRat pc.2.2.2.2.1.2.2.2.2.2.1 pc.2.2.2.2.1.2.2.2.2.2.2).1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            linarith only [hin_b.1, hR, hin2.1.2, hsp_bd.2]
          · have hR : (thIv.2 : ℝ) / (ONE : ℝ) ≤ ((ivRat pc.2.2.2.2.1.2.2.2.2.2.1 pc.2.2.2.2.1.2.2.2.2.2.2).1 : ℝ) / (ONE : ℝ) := by
              rw [div_le_div_iff_of_pos_right hO1]; exact_mod_cast h
            linarith only [hin_b.1, hR, inIv_th.2, hsp.1]
        obtain ⟨lam, hlam, heq⟩ := hL_comb hka_lo hka_le hkb_ge hkb_hi
        exact ⟨refl60 (L_real (-sp)), hK_mem,
          inBoxHull_pair (inVec2_v2Refl60 (inVec2_L_real (inIv_rat _ hka) hKa)) (inVec2_v2Refl60 (inVec2_L_real (inIv_rat _ hkb) hKb)) hlam (by rw [heq, refl60_add, refl60_smul, refl60_smul])⟩)
    obtain ⟨g1, hg1_hex, hg1_C, hg1_E, hg1_Ep, hg1_ch⟩ := hres
    have hg_img : (gPre.trans g1) '' O = g1 '' O' := by rw [hO'eq]; ext z; simp [Set.mem_image, IsometryEquiv.trans_apply]
    refine ⟨gPre.trans g1, ?_, ?_, ?_⟩
    · rw [hg_img, slantedPal_iff_cuts]
      exact ⟨hg1_hex, fun z hz => le_trans ((hO'.image_isometry g1).dot2_le_supportFn _ hz) hg1_C.le,
        fun z hz => le_trans ((hO'.image_isometry g1).dot2_le_supportFn _ hz) hg1_E.le⟩
    · rw [hg_img]
      exact avoid_EH_of_hEp_le hg1_hex fun z hz => le_trans ((hO'.image_isometry g1).dot2_le_supportFn _ hz) hg1_Ep.le
    · rw [hg_img]; exact hg1_ch
  have hp9_1 := prop9_enter_AHstar hO hOS hA1
  have hp9_2 := prop9_enter_AHstar (hO.image_isometry (reflIso (Real.pi / 3))) hp9_1.2.2.1 hA2
  obtain ⟨p1, hp1O, s1, hs1, t1, ht1, rfl, hAH1⟩ := hA1
  obtain ⟨p2, hp2_rO, s2, hs2, t2, ht2, rfl, hAH2⟩ := hA2
  have hq2O : refl60 (X_real s2 t2) ∈ O := by
    obtain ⟨q, hqO, hqeq⟩ := hp2_rO; rw [← hqeq, refl60_invol]; exact hqO
  obtain ⟨s, hs, hLsO⟩ := hp9_1.2.2.2.2.1
  obtain ⟨t, ht, hNtO⟩ := hp9_1.2.2.2.2.2
  obtain ⟨msp, hmsp, hLmsp_rO⟩ := hp9_2.2.2.2.2.1
  set sp : ℝ := -msp
  have hsp : sp ∈ Icc (-th_R) th_R := ⟨by linarith only [hmsp.2], by linarith only [hmsp.1]⟩
  have hLmsp_eq : -sp = msp := neg_neg msp
  have hKO : refl60 (L_real (-sp)) ∈ O := by
    rw [hLmsp_eq]; obtain ⟨q, hqO, hqeq⟩ := hLmsp_rO; rw [← hqeq]; unfold refl60; rw [reflIso_invol]; exact hqO
  have h1 : ‖X_real s1 t1 - L_real s‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hp1O _ hLsO
  have h2 : ‖X_real s1 t1 - N_real t‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hp1O _ hNtO
  have h3 : ‖L_real s - refl60 (L_real (-sp))‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hLsO _ hKO
  have h4 : ‖X_real s2 t2 - L_real (-sp)‖ ≤ 1 := by
    have hd := refl60_isometry (X_real s2 t2) (L_real (-sp))
    have hle : ‖refl60 (X_real s2 t2) - refl60 (L_real (-sp))‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hq2O _ hKO
    linarith only [hd, hle]
  have h5 : ‖X_real s2 t2 - N_real (-t)‖ ≤ 1 := by
    have hd := refl60_isometry (X_real s2 t2) (N_real (-t))
    rw [refl60_N_real, neg_neg] at hd
    have hle : ‖refl60 (X_real s2 t2) - N_real t‖ ≤ 1 := by simpa [Complex.dist_eq] using hO.2.1 _ hq2O _ hNtO
    linarith only [hd, hle]
  obtain ⟨hsum_s, hsum_t, hA1_neg, hA2_neg, hs_bd, ht_bd, hsp_bd⟩ :=
    antipodal_overlap_real hs1 ht1 hs2 ht2 hs hsp ht hAH1 hAH2 h1 h2 h3 h4 h5
  have hlocate : ∀ (u v : ℝ), u ∈ Icc (-th_R) th_R → v ∈ Icc (-tau_R) tau_R →
      inAHstar_st u v → inAHstar_st (-u) (-v) →
      (0 ≤ u → ∃ i < 11, ∃ st, STRIPS_DATA[i]? = some st ∧ inStripReal st u v) ∧
      (u < 0 → ∃ i, 11 ≤ i ∧ i < 22 ∧ ∃ st, STRIPS_DATA[i]? = some st ∧ inStripReal st u v) := by
    intro u v hu hv hA hAn
    constructor
    · intro hu0
      obtain ⟨iP, _, hiP, _, _, stP, _, hstP, _, hinP, _⟩ := hS3 u v hu0 hu.2 hv hA hAn
      exact ⟨iP, hiP, stP, hstP, hinP⟩
    · intro hun
      obtain ⟨_, iN, _, hiN1, hiN2, _, stN, _, hstN, _, hinN⟩ :=
        hS3 (-u) (-v) (by linarith only [hun]) (by linarith only [hu.1]) ⟨by linarith only [hv.2], by linarith only [hv.1]⟩ hAn (by simpa using hA)
      exact ⟨iN, hiN1, hiN2, stN, hstN, by simpa using hinN⟩
  have hfeas_go : ∀ (O' : Set Plane) (gPre : Plane ≃ᵢ Plane),
      O' = gPre '' O → O' ⊆ slantedPal σ_rad → (∀ z ∈ O', z ∉ E_H) →
      ∀ (a1 b1 a2 b2 c cp d : ℝ),
        a1 ∈ Icc (-th_R) th_R → b1 ∈ Icc (-tau_R) tau_R →
        a2 ∈ Icc (-th_R) th_R → b2 ∈ Icc (-tau_R) tau_R →
        c ∈ Icc (-th_R) th_R → cp ∈ Icc (-th_R) th_R → d ∈ Icc (-tau_R) tau_R →
        X_real a1 b1 ∈ O' → refl60 (X_real a2 b2) ∈ O' →
        L_real c ∈ O' → N_real d ∈ O' → refl60 (L_real (-cp)) ∈ O' →
        0 ≤ a1 + a2 → b1 + b2 ≤ 0 →
        (-a2 ≤ c ∧ c ≤ a1) → (b1 ≤ d ∧ d ≤ -b2) → (-a1 ≤ -cp ∧ -cp ≤ a2) →
        supportFn O' nDp_R ≤ 1 / 2 → supportFn O' nFp_R ≤ 1 / 2 →
        ∀ (i1 i2 : Nat) (st1 st2 : StripBox),
          i1 < 11 → i2 < 22 → (i2 ≤ i1 ∨ 11 ≤ i2) →
          STRIPS_DATA[i1]? = some st1 → STRIPS_DATA[i2]? = some st2 →
          inStripReal st1 a1 b1 → inStripReal st2 a2 b2 →
          ∃ g : Plane ≃ᵢ Plane,
            g '' O ⊆ slantedPal σ_rad ∧ (∀ z ∈ g '' O, z ∉ E_H) ∧
            ∀ ch ∈ GAMMA_STAR_CHORDS,
              ∃ (u : Plane) (ub : ℝ), 0 < u.im ∧ supportFn (g '' O) u ≤ ub ∧
                ∀ qa qb : Plane, inVec2 qa ch.1 → inVec2 qb ch.2.1 →
                  ub < min (dot2 u qa) (dot2 u qb) - u.im * ((ch.2.2 : ℝ) / (ONE : ℝ)) := by
    intro O' gPre hO'eq hO'S hO'EH a1 b1 a2 b2 c cp d ha1 hb1 ha2 hb2 hc hcp hd
      hp1 hq2 hLc hNd hK hs0 ht0 hcbd hdbd hcpbd hDp' hFp' i1 i2 st1 st2 hi1 hi2 hord hst1 hst2 hin1 hin2
    have hs_f : 0 ≤ st1.1.2 + st2.1.2 := by
      have h1 : (0 : ℝ) ≤ ((st1.1.2 + st2.1.2 : Int) : ℝ) / (ONE : ℝ) := by
        rw [Int.cast_add, add_div]; linarith only [hs0, hin1.1.2, hin2.1.2]
      have h2 : (0 : ℝ) ≤ ((st1.1.2 + st2.1.2 : Int) : ℝ) :=
        (div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith only [h.2, hO1])
      exact_mod_cast h2
    have ht_f : st1.2.1.1 + st2.2.1.1 ≤ 0 := by
      have h1 : ((st1.2.1.1 + st2.2.1.1 : Int) : ℝ) / (ONE : ℝ) ≤ 0 := by
        rw [Int.cast_add, add_div]; linarith only [ht0, hin1.2.1.1, hin2.2.1.1]
      have h2 : ((st1.2.1.1 + st2.2.1.1 : Int) : ℝ) ≤ 0 :=
        (div_nonpos_iff.mp h1).elim (fun h => by linarith only [h.2, hO1]) (fun h => h.1)
      exact_mod_cast h2
    have hcov := checkFeasiblePairs63_sound hFeas hi1 hi2 hord hst1 hst2 hs_f ht_f
    exact hrun_pair O' gPre hO'eq hO'S hO'EH a1 b1 a2 b2 c cp d ha1 hb1 ha2 hb2 hc hcp hd
      hp1 hq2 hLc hNd hK hcbd hdbd hcpbd hDp' hFp' i1 i2 st1 st2 hcov hst1 hst2 hin1 hin2
  have hO_r_mems : X_real s2 t2 ∈ refl60 '' O ∧ refl60 (X_real s1 t1) ∈ refl60 '' O ∧
      L_real (-sp) ∈ refl60 '' O ∧ N_real (-t) ∈ refl60 '' O ∧ refl60 (L_real s) ∈ refl60 '' O :=
    ⟨hp2_rO, ⟨X_real s1 t1, hp1O, rfl⟩, by rw [hLmsp_eq]; exact hLmsp_rO,
     by rw [← refl60_N_real]; exact ⟨N_real t, hNtO, rfl⟩, ⟨L_real s, hLsO, rfl⟩⟩
  rcases le_or_gt 0 s1 with hs1_nn | hs1_neg
  · obtain ⟨i1, hi1, st1, hst1, hin1⟩ := (hlocate s1 t1 hs1 ht1 hAH1 hA1_neg).1 hs1_nn
    rcases le_or_gt 0 s2 with hs2_nn | hs2_neg
    · obtain ⟨i2, hi2, st2, hst2, hin2⟩ := (hlocate s2 t2 hs2 ht2 hAH2 hA2_neg).1 hs2_nn
      rcases le_or_gt i2 i1 with hle | hgt
      · exact hfeas_go O (IsometryEquiv.refl Plane) (by ext z; exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩) hOS hOEH s1 t1 s2 t2 s sp t hs1 ht1 hs2 ht2 hs hsp ht
          hp1O hq2O hLsO hNtO hKO hsum_s hsum_t hs_bd ht_bd hsp_bd hp9_1.1 hp9_1.2.1 i1 i2 st1 st2 hi1 (by omega) (Or.inl hle) hst1 hst2 hin1 hin2
      · exact hfeas_go (refl60 '' O) (reflIso (Real.pi / 3)) rfl hp9_1.2.2.1 hp9_1.2.2.2.1 s2 t2 s1 t1 (-sp) (-s) (-t) hs2 ht2 hs1 ht1
          ⟨by linarith only [hsp.2], by linarith only [hsp.1]⟩ ⟨by linarith only [hs.2], by linarith only [hs.1]⟩ ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
          hO_r_mems.1 hO_r_mems.2.1 hO_r_mems.2.2.1 hO_r_mems.2.2.2.1 (by simpa using hO_r_mems.2.2.2.2)
          (by linarith only [hsum_s]) (by linarith only [hsum_t])
          ⟨hsp_bd.1, hsp_bd.2⟩ ⟨by linarith only [ht_bd.2], by linarith only [ht_bd.1]⟩ ⟨by linarith only [hs_bd.1], by linarith only [hs_bd.2]⟩
          hp9_2.1 hp9_2.2.1 i2 i1 st2 st1 hi2 (by omega) (Or.inl hgt.le) hst2 hst1 hin2 hin1
    · obtain ⟨i2, hi2a, hi2b, st2, hst2, hin2⟩ := (hlocate s2 t2 hs2 ht2 hAH2 hA2_neg).2 hs2_neg
      exact hfeas_go O (IsometryEquiv.refl Plane) (by ext z; exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩) hOS hOEH s1 t1 s2 t2 s sp t hs1 ht1 hs2 ht2 hs hsp ht
        hp1O hq2O hLsO hNtO hKO hsum_s hsum_t hs_bd ht_bd hsp_bd hp9_1.1 hp9_1.2.1 i1 i2 st1 st2 hi1 hi2b (Or.inr hi2a) hst1 hst2 hin1 hin2
  · have hs2_nn : 0 ≤ s2 := by linarith only [hsum_s, hs1_neg]
    obtain ⟨i2, hi2, st2, hst2, hin2⟩ := (hlocate s2 t2 hs2 ht2 hAH2 hA2_neg).1 hs2_nn
    obtain ⟨i1, hi1a, hi1b, st1, hst1, hin1⟩ := (hlocate s1 t1 hs1 ht1 hAH1 hA1_neg).2 hs1_neg
    exact hfeas_go (refl60 '' O) (reflIso (Real.pi / 3)) rfl hp9_1.2.2.1 hp9_1.2.2.2.1 s2 t2 s1 t1 (-sp) (-s) (-t) hs2 ht2 hs1 ht1
      ⟨by linarith only [hsp.2], by linarith only [hsp.1]⟩ ⟨by linarith only [hs.2], by linarith only [hs.1]⟩ ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      hO_r_mems.1 hO_r_mems.2.1 hO_r_mems.2.2.1 hO_r_mems.2.2.2.1 (by simpa using hO_r_mems.2.2.2.2)
      (by linarith only [hsum_s]) (by linarith only [hsum_t])
      ⟨hsp_bd.1, hsp_bd.2⟩ ⟨by linarith only [ht_bd.2], by linarith only [ht_bd.1]⟩ ⟨by linarith only [hs_bd.1], by linarith only [hs_bd.2]⟩
      hp9_2.1 hp9_2.2.1 i2 i1 st2 st1 hi2 hi1b (Or.inr hi1a) hst2 hst1 hin2 hin1

end C13b
