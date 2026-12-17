module

public import LebesgueCover.ZeroGammaGeom
public import LebesgueCover.AngleSelect
public import LebesgueCover.PolygonSound


@[expose] public section

open Set MeasureTheory Real Complex
open scoped ENNReal

namespace C13b.ZG


private lemma eq_zero_of_dot2_zero {n1 n2 v : Plane} (hcr : cross2 n1 n2 ≠ 0)
    (h1 : dot2 n1 v = 0) (h2 : dot2 n2 v = 0) : v = 0 := by
  simp only [dot2, cross2] at hcr h1 h2
  apply Complex.ext
  · have : (n1.re * n2.im - n1.im * n2.re) * v.re = 0 := by linear_combination n2.im * h1 - n1.im * h2
    exact (mul_eq_zero.mp this).resolve_left hcr
  · have : (n1.re * n2.im - n1.im * n2.re) * v.im = 0 := by linear_combination -n2.re * h1 + n1.re * h2
    exact (mul_eq_zero.mp this).resolve_left hcr

private lemma cone_dot_nonpos {n1 n2 n v : Plane}
    (h12 : 0 < cross2 n1 n2) (h1 : 0 ≤ cross2 n1 n) (h2 : 0 ≤ cross2 n n2)
    (hv1 : dot2 n1 v ≤ 0) (hv2 : dot2 n2 v ≤ 0) : dot2 n v ≤ 0 := by
  have hid : cross2 n1 n2 * dot2 n v = cross2 n n2 * dot2 n1 v + cross2 n1 n * dot2 n2 v := by
    simp [cross2, dot2]; ring
  nlinarith only [hid, h12, h1, h2, hv1, hv2]

private lemma dot2_arc_pt {P C : Plane} (h : ‖P - C‖ = 1) :
    dot2 (P - C) P = 1 + dot2 (P - C) C := by
  have := dot2_sub_right (P - C) P C
  rw [dot2_self, h, one_pow] at this; linarith

private lemma in_tri_of_cut {n1 n2 P1 P2 W n z : Plane} {d1 d2 d : ℝ}
    (hcr : 0 < cross2 n1 n2)
    (hc1 : 0 ≤ cross2 n1 n) (hc2 : 0 ≤ cross2 n n2)
    (h1P1 : dot2 n1 P1 = d1) (h1W : dot2 n1 W = d1)
    (h2P2 : dot2 n2 P2 = d2) (h2W : dot2 n2 W = d2)
    (h1P2 : dot2 n1 P2 < d1) (h2P1 : dot2 n2 P1 < d2)
    (hz1 : dot2 n1 z ≤ d1) (hz2 : dot2 n2 z ≤ d2)
    (hnP1 : dot2 n P1 ≤ d) (hnP2 : dot2 n P2 ≤ d)
    (hnz : d < dot2 n z) :
    ∃ r s t : ℝ, 0 < r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r + s + t = 1 ∧ z = r • W + s • P1 + t • P2 := by
  set den1 := dot2 n2 (P1 - W)
  set den2 := dot2 n1 (P2 - W)
  have hd1 : den1 < 0 := by change dot2 n2 (P1 - W) < 0; rw [dot2_sub_right]; linarith
  have hd2 : den2 < 0 := by change dot2 n1 (P2 - W) < 0; rw [dot2_sub_right]; linarith
  set s := dot2 n2 (z - W) / den1
  set t := dot2 n1 (z - W) / den2
  have hs : 0 ≤ s := div_nonneg_of_nonpos (by rw [dot2_sub_right]; linarith) hd1.le
  have ht : 0 ≤ t := div_nonneg_of_nonpos (by rw [dot2_sub_right]; linarith) hd2.le
  have hdec : z - W = s • (P1 - W) + t • (P2 - W) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dot2_zero hcr.ne'
    · rw [dot2_sub_right, dot2_add_right, dot2_smul_right, dot2_smul_right]
      have h0 : dot2 n1 (P1 - W) = 0 := by rw [dot2_sub_right, h1P1, h1W, sub_self]
      have ht' : t * dot2 n1 (P2 - W) = dot2 n1 (z - W) := div_mul_cancel₀ _ hd2.ne
      rw [h0, mul_zero, zero_add, ht', sub_self]
    · rw [dot2_sub_right, dot2_add_right, dot2_smul_right, dot2_smul_right]
      have h0 : dot2 n2 (P2 - W) = 0 := by rw [dot2_sub_right, h2P2, h2W, sub_self]
      have hs' : s * dot2 n2 (P1 - W) = dot2 n2 (z - W) := div_mul_cancel₀ _ hd1.ne
      rw [h0, mul_zero, add_zero, hs', sub_self]
  have ha1 : dot2 n (P1 - W) ≤ 0 := cone_dot_nonpos hcr hc1 hc2 (by rw [dot2_sub_right]; linarith) hd1.le
  have ha2 : dot2 n (P2 - W) ≤ 0 := cone_dot_nonpos hcr hc1 hc2 hd2.le (by rw [dot2_sub_right]; linarith)
  have hst : s + t < 1 := by
    by_contra hge; push Not at hge
    have hdz : dot2 n z = dot2 n W + s * dot2 n (P1 - W) + t * dot2 n (P2 - W) := by
      have := congrArg (dot2 n) hdec
      rw [dot2_sub_right, dot2_add_right, dot2_smul_right, dot2_smul_right] at this; linarith
    have b1 : dot2 n W + dot2 n (P1 - W) ≤ d := by rw [dot2_sub_right]; linarith
    have b2 : dot2 n W + dot2 n (P2 - W) ≤ d := by rw [dot2_sub_right]; linarith
    have hcomb : s * dot2 n (P1 - W) + t * dot2 n (P2 - W) ≤ 0 := by nlinarith only [hs, ht, ha1, ha2]
    nlinarith only [hge, hs, ht, b1, b2, hcomb, hdz, hnz]
  refine ⟨1 - s - t, s, t, by linarith, hs, ht, by ring, ?_⟩
  rw [sub_eq_iff_eq_add] at hdec; rw [hdec]; module

private lemma tri_dot_pos {m W P1 P2 z : Plane} {c r s t : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : r + s + t = 1)
    (hz : z = r • W + s • P1 + t • P2)
    (hW : c < dot2 m W) (hP1 : c ≤ dot2 m P1) (hP2 : c ≤ dot2 m P2) : c < dot2 m z := by
  rw [hz, dot2_add_right, dot2_add_right, dot2_smul_right, dot2_smul_right, dot2_smul_right]
  have h1 := mul_lt_mul_of_pos_left hW hr
  have h2 := mul_le_mul_of_nonneg_left hP1 hs
  have h3 := mul_le_mul_of_nonneg_left hP2 ht
  have hc : r * c + s * c + t * c = c := by linear_combination c * hsum
  linarith only [h1, h2, h3, hc]


private lemma regHex_abs_re_im {z : Plane} (hz : z ∈ regHex) : |z.re| ≤ 1 / 2 ∧ |z.im| ≤ 3 / 5 := by
  have hre1 : z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.1
  have hre2 : -(1 / 2 : ℝ) ≤ z.re := by
    have h : -z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using hz.2.2.2.1
    linarith
  have hn := regHex_norm_le hz
  have him : |z.im| ≤ 3 / 5 := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : 1 / Real.sqrt 3 ≤ 3 / 5 := by
      rw [div_le_iff₀ hs3p]; nlinarith only [hs3, hs3p]
    linarith
  exact ⟨abs_le.mpr ⟨hre2, hre1⟩, him⟩

private lemma reflIso_pi_div_three_regHex {p : Plane} (hp : p ∈ regHex) : S_R p ∈ regHex := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  have h6 : ∀ a : ℝ, dot2 (unitVec a) (S_R p) = dot2 (unitVec (2 * Real.pi / 3 - a)) p := fun a => by
    rw [S_R, dot2_unitVec_reflIso]; congr 2; ring
  have hper : ∀ α β : ℝ, (∃ k : ℤ, α = β + k * (2 * Real.pi)) → unitVec α = unitVec β := by
    rintro α β ⟨k, rfl⟩
    apply Complex.ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h6 0, show 2 * Real.pi / 3 - 0 = 2 * Real.pi / 3 by ring]; exact h2
  · rw [h6 _, show 2 * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring]; exact h1
  · rw [h6 _, show 2 * Real.pi / 3 - 2 * Real.pi / 3 = 0 by ring]; exact h0
  · rw [h6 _, show 2 * Real.pi / 3 - Real.pi = -Real.pi / 3 by ring]; exact h5
  · rw [h6 _, hper _ (-2 * Real.pi / 3) ⟨1, by push_cast; ring⟩]; exact h4
  · rw [h6 _, show 2 * Real.pi / 3 - -Real.pi / 3 = Real.pi by ring]; exact h3

private lemma reflIso_k_pi_div_six_regHex (k : ℤ) {p : Plane} (hp : p ∈ regHex) :
    reflIso (k * (Real.pi / 6)) p ∈ regHex := by
  have heq : reflIso (k * (Real.pi / 6)) p = rotIso (((k - 2 : ℤ) : ℝ) * (Real.pi / 3)) (S_R p) := by
    simp only [reflIso_apply, rotIso_apply, S_R, ← mul_assoc]
    congr 1; rw [unitVec_add_mul]; congr 1; push_cast; ring
  rw [heq]; exact rotIso_k_pi_div_three_regHex (k - 2) (reflIso_pi_div_three_regHex hp)

private lemma zero_mem_of_regHex {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    (0 : Plane) ∈ M := by
  apply hM.2.2; intro x hx
  rw [Complex.dist_eq, zero_sub, norm_neg]
  have hn := regHex_norm_le (hsub hx)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 1 / Real.sqrt 3 ≤ 1 := by rw [div_le_one hs3p]; nlinarith only [hs3, hs3p]
  linarith

private lemma exists_support_eq_half {M : Set Plane} (hM : IsOrbiform M)
    {e : Plane} (he : ‖e‖ = 1) (hp : ∀ x ∈ M, dot2 e x ≤ 1 / 2)
    (hm : ∀ x ∈ M, dot2 (-e) x ≤ 1 / 2) :
    ∃ x ∈ M, dot2 (-e) x = 1 / 2 ∧ x + e ∈ M := by
  have hne : ‖-e‖ = 1 := by rwa [norm_neg]
  have hcw := hM.constant_width he
  have h1 : supportFn M e ≤ 1 / 2 := (hM.supportFn_le_iff e _).mpr hp
  have h2 : supportFn M (-e) ≤ 1 / 2 := (hM.supportFn_le_iff (-e) _).mpr hm
  have heq : supportFn M (-e) = 1 / 2 := by linarith
  obtain ⟨x, hx, hxd, hxmax⟩ := hM.exists_support_point (-e)
  have hxm := hM.sub_unit_mem_of_support hne hx hxmax
  rw [sub_neg_eq_add] at hxm
  exact ⟨x, hx, hxd.trans heq, hxm⟩

private lemma exists_support_params {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex) :
    ∃ b c d : ℝ,
      N_R b ∈ M ∧ L_R c ∈ M ∧ M_R d ∈ M ∧
      M_R d + u_R ∈ M ∧ N_R b + v_R ∈ M ∧ L_R c + w_R ∈ M := by
  obtain ⟨xu, hxu, hxu_d, hxu_p⟩ := exists_support_eq_half hM norm_u_R
    (fun x hx => by simpa [u_R_eq_unitVec] using (hsub hx).1)
    (fun x hx => by simpa [neg_u_R_eq_unitVec] using (hsub hx).2.2.2.1)
  obtain ⟨xv, hxv, hxv_d, hxv_p⟩ := exists_support_eq_half hM norm_v_R
    (fun x hx => by simpa [v_R_eq_unitVec] using (hsub hx).2.1)
    (fun x hx => by simpa [neg_v_R_eq_unitVec] using (hsub hx).2.2.2.2.1)
  obtain ⟨xw, hxw, hxw_d, hxw_p⟩ := exists_support_eq_half hM norm_w_R
    (fun x hx => by simpa [w_R_eq_unitVec] using (hsub hx).2.2.1)
    (fun x hx => by simpa [neg_w_R_eq_unitVec] using (hsub hx).2.2.2.2.2)
  have hN : xv = N_R (dot2 j_R xv) := by
    have hd := ortho_decomp norm_v_R xv
    rw [dot2_neg_left] at hxv_d
    rw [show dot2 v_R xv = -(1 / 2) by linarith] at hd
    exact hd
  have hL : xw = L_R (dot2 k_R xw) := by
    have hd := ortho_decomp norm_w_R xw
    rw [dot2_neg_left] at hxw_d
    rw [show dot2 w_R xw = -(1 / 2) by linarith] at hd
    have hk : dot2 (Jvec w_R) xw • Jvec w_R = dot2 k_R xw • k_R := by
      simp only [k_R, dot2_neg_left, neg_smul, smul_neg, neg_neg]
    rw [hk] at hd; exact hd
  have hM' : xu = M_R xu.im := by
    apply Complex.ext
    · simp only [dot2, u_R, Complex.neg_re, Complex.neg_im, neg_mul, one_mul] at hxu_d
      simp only [M_R]; linarith
    · rfl
  exact ⟨dot2 j_R xv, dot2 k_R xw, xu.im,
    hN ▸ hxv, hL ▸ hxw, hM' ▸ hxu, hM' ▸ hxu_p, hN ▸ hxv_p, hL ▸ hxw_p⟩

private lemma norm_sub_le_one {M : Set Plane} (hM : IsOrbiform M) {x y : Plane}
    (hx : x ∈ M) (hy : y ∈ M) : ‖x - y‖ ≤ 1 := by
  simpa [Complex.dist_eq] using hM.2.1 x hx y hy

private lemma dot2_sub_le_one {M : Set Plane} (hM : IsOrbiform M) {e x y : Plane}
    (he : ‖e‖ = 1) (hx : x ∈ M) (hy : y ∈ M) : dot2 e (x - y) ≤ 1 :=
  (dot2_le_norm_of_unit he _).trans (norm_sub_le_one hM hx hy)

private lemma exists_on_half_line {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {e : Plane} (hge : 1 / 2 ≤ supportFn M e) : ∃ y ∈ M, dot2 e y = 1 / 2 := by
  obtain ⟨x, hx, hxd, _⟩ := hM.exists_support_point e
  have h0 : (0 : Plane) ∈ M := zero_mem_of_regHex hM hsub
  have hxpos : 1 / 2 ≤ dot2 e x := hxd ▸ hge
  set s := (1 / 2 : ℝ) / dot2 e x
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr hxpos
  refine ⟨(1 - s) • (0 : Plane) + s • x, hM.convex h0 hx (by linarith) hs0 (by ring), ?_⟩
  rw [smul_zero, zero_add, dot2_smul_right]; exact div_mul_cancel₀ _ (by linarith)


private lemma single_point_dual {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    {y : Plane} (hy : S_R y ∈ M) :
    m0_R + dot2 gz_R (y - V_R) ≤ hexDev M δ_R := by
  obtain ⟨b, c, d, hNb, _, hMd, _, _, _⟩ := exists_support_params hM hsub
  obtain ⟨hlam, hmu, hH0y, hty, _, _, _⟩ := dual_ineqs
  have hpbj := pbj_pos; have hpck := pck_pos
  have hSNb : ‖y - N_R (-b)‖ ≤ 1 := by
    have h1 : ‖S_R y - N_R b‖ ≤ 1 := norm_sub_le_one hM hy hNb
    have heq : dist (S_R y) (S_R (N_R (-b))) = dist y (N_R (-b)) := (reflIso (Real.pi / 3)).dist_eq y (N_R (-b))
    rw [S_R_N, neg_neg, Complex.dist_eq, Complex.dist_eq] at heq; linarith
  have hSMd : ‖y - L_R d‖ ≤ 1 := by
    have h1 : ‖S_R y - M_R d‖ ≤ 1 := norm_sub_le_one hM hy hMd
    have heq : dist (S_R y) (S_R (L_R d)) = dist y (L_R d) := (reflIso (Real.pi / 3)).dist_eq y (L_R d)
    rw [S_R_L, Complex.dist_eq, Complex.dist_eq] at heq; linarith
  have hb_lb : bV_R + dot2 gb_R (y - V_R) ≤ -b := by
    have h1 : dot2 pb_R (y - N_R (-b)) ≤ 1 := (dot2_le_norm_of_unit norm_pb _).trans hSNb
    have hpb1 : dot2 pb_R pb_R = 1 := by rw [dot2_self, norm_pb, one_pow]
    have hsp : y - N_R (-b) = pb_R + (y - V_R) + (bV_R + b) • j_R := by simp only [pb_R, NbV_R, N_R]; module
    rw [hsp, dot2_add_right, dot2_add_right, dot2_smul_right, hpb1] at h1
    have hgb : dot2 gb_R (y - V_R) = dot2 pb_R (y - V_R) / dot2 pb_R j_R := by rw [gb_R, dot2_smul_left]; ring
    rw [hgb]; have h2 : dot2 pb_R (y - V_R) / dot2 pb_R j_R ≤ -b - bV_R := (div_le_iff₀ hpbj).mpr (by linarith)
    linarith
  have hd_lb : Da_R + dot2 gc_R (y - V_R) ≤ d := by
    have h1 : dot2 pc_R (y - L_R d) ≤ 1 := (dot2_le_norm_of_unit norm_pc _).trans hSMd
    have hpc1 : dot2 pc_R pc_R = 1 := by rw [dot2_self, norm_pc, one_pow]
    have hsp : y - L_R d = pc_R + (y - V_R) + (Da_R - d) • k_R := by simp only [pc_R, G_R, L_R]; module
    rw [hsp, dot2_add_right, dot2_add_right, dot2_smul_right, hpc1] at h1
    have hgc : dot2 gc_R (y - V_R) = dot2 pc_R (y - V_R) / dot2 pc_R k_R := by rw [gc_R, dot2_smul_left]; ring
    rw [hgc]; have h2 : dot2 pc_R (y - V_R) / dot2 pc_R k_R ≤ d - Da_R := (div_le_iff₀ hpck).mpr (by linarith)
    linarith
  have hh0 : dot2 n0_R (S_R y) ≤ hAng M δ_R := by
    rw [hAng, ← n0_R_eq]; exact hM.dot2_le_supportFn n0_R hy
  have hh1 : hAng M (δ_R + Real.pi / 3) ≤ 1 + dot2 n1_R (N_R b) := by
    rw [hAng, ← n1_R_eq]
    have hcw := hM.constant_width (u := n1_R) (by rw [n1_R_eq]; exact norm_unitVec _)
    have hle := hM.dot2_le_supportFn (-n1_R) hNb
    rw [dot2_neg_left] at hle; linarith
  have hh2_neg : supportFn M (-n2_R) ≤ lam_R * (1 / 2) + mu_R * (1 + dot2 H0_R (M_R d)) := by
    rw [hM.supportFn_le_iff]; intro z hz
    rw [neg_n2_eq den_pos.ne', dot2_add_left, dot2_smul_left, dot2_smul_left]
    have hwz : dot2 (-w_R) z ≤ 1 / 2 := by simpa [neg_w_R_eq_unitVec] using (hsub hz).2.2.2.2.2
    have hHz : dot2 H0_R z ≤ 1 + dot2 H0_R (M_R d) := by
      have := dot2_sub_le_one hM norm_H0 hz hMd; rw [dot2_sub_right] at this; linarith
    nlinarith only [hlam, hmu, hwz, hHz]
  have hh2 : 1 - lam_R * (1 / 2) - mu_R * (1 + dot2 H0_R (M_R d)) ≤ hAng M (δ_R + 2 * Real.pi / 3) := by
    rw [hAng, ← n2_R_eq]
    have hcw := hM.constant_width (u := n2_R) (by rw [n2_R_eq]; exact norm_unitVec _)
    linarith only [hcw, hh2_neg]
  have hterm0 : dot2 n0_R (S_R y) = dot2 (S_R V_R) n0_R + dot2 (S_R n0_R) (y - V_R) := by
    rw [dot2_comm (S_R V_R) n0_R, dot2_sub_right, dot2_S_R_left, dot2_S_R_left]; ring
  have hterm1 : -dot2 n1_R (N_R b) = -dot2 NmbV_R n1_R + turn_R.im * (-b - bV_R) := by
    have hsp : N_R b - NmbV_R = (b + bV_R) • j_R := by simp only [N_R, NmbV_R]; module
    have h := congrArg (dot2 n1_R) hsp
    rw [dot2_sub_right, dot2_smul_right, dot2_n1_j, dot2_comm n1_R NmbV_R] at h; linarith
  have hterm2 : -mu_R * dot2 H0_R (M_R d) = -mu_R * dot2 H0_R MDa_R + (-(mu_R * H0_R.im)) * (d - Da_R) := by
    have h : dot2 H0_R (M_R d) - dot2 H0_R MDa_R = H0_R.im * (d - Da_R) := by
      simp only [dot2, M_R, MDa_R]; ring
    linear_combination -mu_R * h
  have hgz : dot2 gz_R (y - V_R) =
      dot2 (S_R n0_R) (y - V_R) + turn_R.im * dot2 gb_R (y - V_R) -
        (mu_R * H0_R.im) * dot2 gc_R (y - V_R) := by
    simp only [gz_R, dot2_add_left, dot2_sub_left, dot2_smul_left]; ring
  have hb' : turn_R.im * (bV_R + dot2 gb_R (y - V_R)) ≤ turn_R.im * (-b) :=
    mul_le_mul_of_nonneg_left hb_lb hty.le
  have hmuH : 0 < -(mu_R * H0_R.im) := by nlinarith only [hmu, hH0y]
  have hd' : (-(mu_R * H0_R.im)) * (Da_R + dot2 gc_R (y - V_R)) ≤ (-(mu_R * H0_R.im)) * d :=
    mul_le_mul_of_nonneg_left hd_lb hmuH.le
  have hb'' : turn_R.im * (-b - bV_R) ≥ turn_R.im * dot2 gb_R (y - V_R) := by linarith only [hb']
  have hd'' : (-(mu_R * H0_R.im)) * (d - Da_R) ≥ (-(mu_R * H0_R.im)) * dot2 gc_R (y - V_R) := by linarith only [hd']
  unfold hexDev m0_R
  linarith only [hh0, hh1, hh2, hterm0, hterm1, hterm2, hgz, hb'', hd'']


private lemma arc_plane_of_witness {M : Set Plane} (hM : IsOrbiform M)
    {p : ExactPlane} {ctr : Vec2Iv} {c w : Plane}
    (hc : inVec2 c ctr) (hchk : checkExactArcPlane p ctr = true)
    (hw : w ∈ M) (hdw : dot2 (planeVec p) (w - c) ≤ 0) {z : Plane} (hz : z ∈ M) :
    z ∈ exactPlaneSet p := by
  have hle := checkExactArcPlane_sound hc hchk (z := c + (z - w)) (by simpa using norm_sub_le_one hM hz hw)
  change dot2 (planeVec p) (c + (z - w)) ≤ planeOff p at hle
  change dot2 (planeVec p) z ≤ planeOff p
  rw [dot2_add_right, dot2_sub_right] at hle
  rw [dot2_sub_right] at hdw; linarith

private lemma auto_tag_mem {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp' : ∀ z ∈ M, dot2 p_R z ≤ 1 / 2) (hEp' : ∀ z ∈ M, dot2 (-q_R) z ≤ 1 / 2)
    {wZ wZb wMa wNa wG z : Plane}
    (hZ : wZ ∈ M) (hZb : wZb ∈ M) (hMa : wMa ∈ M) (hNa : wNa ∈ M) (hG : wG ∈ M) (hz : z ∈ M)
    (hwZ : ∀ n : Plane, 0 ≤ cross2 (-u_R) n → 0 ≤ cross2 n nUZ_R → dot2 n (wZ - Z_R) ≤ 0)
    (hwZb : ∀ n : Plane, 0 ≤ cross2 nTZ_R n → 0 ≤ cross2 n (-q_R) → dot2 n (wZb - Zb_R) ≤ 0)
    (hwMa : ∀ n : Plane, 0 ≤ cross2 nGM_R n → 0 ≤ cross2 n p_R → dot2 n (wMa - Ma_R) ≤ 0)
    (hwNa : ∀ n : Plane, 0 ≤ cross2 v_R n → 0 ≤ cross2 n nIN_R → dot2 n (wNa - Na_R) ≤ 0)
    (hwG : ∀ n : Plane, 0 ≤ cross2 nVG_R n → 0 ≤ cross2 n w_R → dot2 n (wG - G_R) ≤ 0)
    (tp : ExactPlane × Nat) (hmem : tp ∈ ZG_TAGGED)
    (h2 : tp.2 ≠ 2) (h12 : tp.2 ≠ 12) (h13 : tp.2 ≠ 13) : z ∈ exactPlaneSet tp.1 := by
  rcases tp with ⟨p, tg⟩
  have hchk := List.all_eq_true.mp zg_tagged_ok (p, tg) hmem
  obtain ⟨hzx, hzy⟩ := regHex_abs_re_im (hsub hz)
  have hcone : ∀ {n1 n2 : Plane} {i1 i2 : Vec2Iv}, inVec2 n1 i1 → inVec2 n2 i2 →
      inConeIv p i1 i2 = true → 0 ≤ cross2 n1 (planeVec p) ∧ 0 ≤ cross2 (planeVec p) n2 := by
    intro n1 n2 i1 i2 hi1 hi2 hc
    simp only [inConeIv, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨nonneg_of_inIv (inIv_v2Cross hi1 (planeVec_inVec2 p)) hc.1,
           nonneg_of_inIv (inIv_v2Cross (planeVec_inVec2 p) hi2) hc.2⟩
  match tg with
  | 0 =>
    simp only [checkZgTagged, decide_eq_true_eq] at hchk
    have hre : -z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using (hsub hz).2.2.2.1
    change dot2 (planeVec p) z ≤ planeOff p
    simp only [dot2, planeVec, planeOff, hchk.1, hchk.2.1, hchk.2.2]
    have hO2 : ((ONE / 2 : Int) : ℝ) = (ONE : ℝ) / 2 := by unfold ONE; norm_num
    rw [Int.cast_neg, Int.cast_zero, hO2, zero_div, zero_mul, add_zero, neg_div,
        div_self one_pos_R.ne', div_right_comm, div_self one_pos_R.ne']; linarith
  | 1 =>
    simp only [checkZgTagged, Bool.and_eq_true] at hchk
    obtain ⟨c1, c2⟩ := hcone (inVec2_neg u_in) nUZ_in hchk.2
    exact arc_plane_of_witness hM Z_in hchk.1 hZ (hwZ _ c1 c2) hz
  | 2 => exact absurd rfl h2
  | 3 =>
    simp only [checkZgTagged, Bool.and_eq_true] at hchk
    obtain ⟨c1, c2⟩ := hcone nTZ_in (inVec2_neg q_in) hchk.2
    exact arc_plane_of_witness hM Zb_in hchk.1 hZb (hwZb _ c1 c2) hz
  | 4 => exact checkExactHalfPlane_sound (inVec2_neg q_in) inIv_half hchk hzx hzy (hEp' z hz)
  | 5 => exact checkExactHalfPlane_sound (inVec2_neg v_in) inIv_half hchk hzx hzy (by simpa [neg_v_R_eq_unitVec] using (hsub hz).2.2.2.2.1)
  | 6 => exact checkExactHalfPlane_sound (inVec2_neg w_in) inIv_half hchk hzx hzy (by simpa [neg_w_R_eq_unitVec] using (hsub hz).2.2.2.2.2)
  | 7 =>
    simp only [checkZgTagged, Bool.and_eq_true] at hchk
    obtain ⟨c1, c2⟩ := hcone nGM_in p_in hchk.2
    exact arc_plane_of_witness hM Ma_in hchk.1 hMa (hwMa _ c1 c2) hz
  | 8 => exact checkExactHalfPlane_sound p_in inIv_half hchk hzx hzy (hCp' z hz)
  | 9 =>
    simp only [checkZgTagged, decide_eq_true_eq] at hchk
    have hre : z.re ≤ 1 / 2 := by simpa [dot2, unitVec] using (hsub hz).1
    change dot2 (planeVec p) z ≤ planeOff p
    simp only [dot2, planeVec, planeOff, hchk.1, hchk.2.1, hchk.2.2]
    have hO2 : ((ONE / 2 : Int) : ℝ) = (ONE : ℝ) / 2 := by unfold ONE; norm_num
    rw [Int.cast_zero, hO2, zero_div, zero_mul, add_zero,
        div_self one_pos_R.ne', div_right_comm, div_self one_pos_R.ne']; linarith
  | 10 => exact checkExactHalfPlane_sound v_in inIv_half hchk hzx hzy (by simpa [v_R_eq_unitVec] using (hsub hz).2.1)
  | 11 =>
    simp only [checkZgTagged, Bool.and_eq_true] at hchk
    obtain ⟨c1, c2⟩ := hcone v_in nIN_in hchk.2
    exact arc_plane_of_witness hM Na_in hchk.1 hNa (hwNa _ c1 c2) hz
  | 12 => exact absurd rfl h12
  | 13 => exact absurd rfl h13
  | 14 =>
    simp only [checkZgTagged, Bool.and_eq_true] at hchk
    obtain ⟨c1, c2⟩ := hcone nVG_in w_in hchk.2
    exact arc_plane_of_witness hM G_in hchk.1 hG (hwG _ c1 c2) hz
  | 15 => exact checkExactHalfPlane_sound w_in inIv_half hchk hzx hzy (by simpa [w_R_eq_unitVec] using (hsub hz).2.2.1)
  | _ + 16 => simp [checkZgTagged] at hchk

private lemma auto_bounds {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2) :
    ∃ _b c d : ℝ,
      L_R c ∈ M ∧ M_R d + u_R ∈ M ∧
      (∀ z ∈ M,
        dot2 nUZ_R z ≤ dUZ_R ∧ dot2 nTZ_R z ≤ dTZ_R ∧
        dot2 nIN_R z ≤ dIN_R ∧ dot2 nVG_R z ≤ dVG_R ∧
        ∀ tp ∈ ZG_TAGGED, tp.2 ≠ 2 → tp.2 ≠ 12 → tp.2 ≠ 13 → z ∈ exactPlaneSet tp.1) := by
  obtain ⟨b, c, d, hNb, hLc, _, hMdu, _, _⟩ := exists_support_params hM hsub
  obtain ⟨hpy, hnqj, hvJq, huJp, hnUZy, hnTZJq, hnGMJp, hnGMk, hnINj, hnVGk⟩ := sprague_ineqs
  obtain ⟨hc1, hc3, hc7, hc11, hc14, _, _, _, _⟩ := cone_ineqs
  have hCp' : ∀ z ∈ M, dot2 p_R z ≤ 1 / 2 := fun z hz => by
    rw [p_R_eq_Cp]; exact (hM.dot2_le_supportFn _ hz).trans hCp
  have hEp' : ∀ z ∈ M, dot2 (-q_R) z ≤ 1 / 2 := fun z hz => by
    rw [neg_q_R_eq_Ep]; exact (hM.dot2_le_supportFn _ hz).trans hEp
  have hd_ge : -a_R ≤ d := by
    have h1 := hCp' (M_R d + u_R) hMdu
    have h2 : dot2 p_R (M_R d + u_R) - dot2 p_R Z_R = (d + a_R) * p_R.im := by
      simp only [dot2, M_R, u_R, Z_R, Complex.add_re, Complex.add_im]; ring
    rw [dot2_p_Z] at h2; nlinarith only [h1, h2, hpy]
  have hb_le : b ≤ a_R := by
    have h1 := hEp' (N_R b) hNb
    have hsp : N_R b - Na_R = (b - a_R) • j_R := by simp only [N_R, Na_R]; module
    have h2 : dot2 (-q_R) (N_R b) - dot2 (-q_R) Na_R = (b - a_R) * dot2 (-q_R) j_R := by
      rw [← dot2_sub_right, hsp, dot2_smul_right]
    rw [dot2_neg_q_Na] at h2; nlinarith only [h1, h2, hnqj]
  have hBp_ge : 1 / 2 ≤ supportFn M q_R := by
    have hcw := hM.constant_width norm_q_R
    have : supportFn M (-q_R) ≤ 1 / 2 := (hM.supportFn_le_iff _ _).mpr hEp'
    linarith
  obtain ⟨yB, hyB, hyBq⟩ := exists_on_half_line hM hsub hBp_ge
  set tB := dot2 (Jvec q_R) (yB - Zb_R)
  have hyB_eq : yB - Zb_R = tB • Jvec q_R := by
    have hd := ortho_decomp norm_q_R (yB - Zb_R)
    rw [dot2_sub_right, hyBq, dot2_q_Zb, sub_self, zero_smul, zero_add] at hd; exact hd
  have htB : tB ≤ 0 := by
    have hv : dot2 v_R yB ≤ 1 / 2 := by simpa [v_R_eq_unitVec] using (hsub hyB).2.1
    have h := congrArg (dot2 v_R) hyB_eq
    rw [dot2_sub_right, dot2_v_Zb, dot2_smul_right] at h; nlinarith only [hv, h, hvJq]
  have hFp_ge : 1 / 2 ≤ supportFn M (-p_R) := by
    have hcw := hM.constant_width norm_p_R
    have : supportFn M p_R ≤ 1 / 2 := (hM.supportFn_le_iff _ _).mpr hCp'
    linarith
  obtain ⟨yF, hyF, hyFp⟩ := exists_on_half_line hM hsub hFp_ge
  set tF := dot2 (Jvec p_R) (yF - Ma_R)
  have hyF_eq : yF - Ma_R = tF • Jvec p_R := by
    have hd := ortho_decomp norm_p_R (yF - Ma_R)
    rw [dot2_neg_left] at hyFp
    have hpMa : dot2 p_R Ma_R = -(1 / 2) := by
      rw [← neg_neg (dot2 p_R Ma_R), ← dot2_neg_left, dot2_neg_p_Ma]
    rw [dot2_sub_right, show dot2 p_R yF = -(1 / 2) by linarith, hpMa, sub_self, zero_smul, zero_add] at hd
    exact hd
  have htF : 0 ≤ tF := by
    have hu : dot2 (-u_R) yF ≤ 1 / 2 := by simpa [neg_u_R_eq_unitVec] using (hsub hyF).2.2.2.1
    have h := congrArg (dot2 u_R) hyF_eq
    rw [dot2_sub_right, dot2_u_Ma, dot2_smul_right] at h
    rw [dot2_neg_left] at hu; nlinarith only [hu, h, huJp]
  have hc_le : c ≤ Da_R := by
    have h1 := dot2_sub_le_one hM norm_nGM hLc hyF
    have h2 : dot2 nGM_R (yF - Ma_R) ≤ 0 := by rw [hyF_eq, dot2_smul_right]; nlinarith only [htF, hnGMJp]
    have h3 : dot2 nGM_R nGM_R = 1 := by rw [dot2_self, norm_nGM, one_pow]
    have h4 : L_R c - G_R = (c - Da_R) • k_R := by simp only [L_R, G_R]; module
    have h5 : dot2 nGM_R (L_R c - G_R) ≤ 0 := by
      have hsp : L_R c - G_R = (L_R c - yF) + (yF - Ma_R) - nGM_R := by simp only [nGM_R]; ring
      rw [hsp, dot2_sub_right, dot2_add_right]; linarith only [h1, h2, h3]
    rw [h4, dot2_smul_right] at h5; nlinarith only [h5, hnGMk]
  have hwZ : ∀ n : Plane, 0 ≤ cross2 (-u_R) n → 0 ≤ cross2 n nUZ_R → dot2 n (M_R d + u_R - Z_R) ≤ 0 :=
    fun n h1 h2 => cone_dot_nonpos hc1 h1 h2
      (by simp only [dot2, u_R, M_R, Z_R, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im]; ring_nf; linarith)
      (by have : dot2 nUZ_R (M_R d + u_R - Z_R) = nUZ_R.im * (d + a_R) := by
            simp only [dot2, u_R, M_R, Z_R, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
          nlinarith only [this, hnUZy, hd_ge])
  have hwZb : ∀ n : Plane, 0 ≤ cross2 nTZ_R n → 0 ≤ cross2 n (-q_R) → dot2 n (yB - Zb_R) ≤ 0 :=
    fun n h1 h2 => cone_dot_nonpos hc3 h1 h2
      (by rw [hyB_eq, dot2_smul_right]; nlinarith only [htB, hnTZJq])
      (by rw [hyB_eq, dot2_smul_right, dot2_neg_left, dot2_comm q_R, dot2_Jvec_self, neg_zero, mul_zero])
  have hwMa : ∀ n : Plane, 0 ≤ cross2 nGM_R n → 0 ≤ cross2 n p_R → dot2 n (yF - Ma_R) ≤ 0 :=
    fun n h1 h2 => cone_dot_nonpos hc7 h1 h2
      (by rw [hyF_eq, dot2_smul_right]; nlinarith only [htF, hnGMJp])
      (by rw [hyF_eq, dot2_smul_right, dot2_comm p_R, dot2_Jvec_self, mul_zero])
  have hwNa : ∀ n : Plane, 0 ≤ cross2 v_R n → 0 ≤ cross2 n nIN_R → dot2 n (N_R b - Na_R) ≤ 0 :=
    fun n h1 h2 => cone_dot_nonpos hc11 h1 h2
      (by rw [show N_R b - Na_R = (b - a_R) • j_R by simp only [N_R, Na_R]; module, dot2_smul_right, dot2_v_j, mul_zero])
      (by rw [show N_R b - Na_R = (b - a_R) • j_R by simp only [N_R, Na_R]; module, dot2_smul_right]; nlinarith only [hb_le, hnINj])
  have hwG : ∀ n : Plane, 0 ≤ cross2 nVG_R n → 0 ≤ cross2 n w_R → dot2 n (L_R c - G_R) ≤ 0 :=
    fun n h1 h2 => cone_dot_nonpos hc14 h1 h2
      (by rw [show L_R c - G_R = (c - Da_R) • k_R by simp only [L_R, G_R]; module, dot2_smul_right]; nlinarith only [hc_le, hnVGk])
      (by rw [show L_R c - G_R = (c - Da_R) • k_R by simp only [L_R, G_R]; module, dot2_smul_right, dot2_w_k, mul_zero])
  have hbnd : ∀ {n c0 w z : Plane}, z ∈ M → ‖n‖ = 1 → w ∈ M → dot2 n (w - c0) ≤ 0 → dot2 n z ≤ 1 + dot2 n c0 := by
    intro n c0 w z hz hn hw' hdw
    have := dot2_sub_le_one hM hn hz hw'; rw [dot2_sub_right] at this hdw; linarith
  exact ⟨b, c, d, hLc, hMdu, fun z hz =>
    ⟨hbnd hz norm_nUZ hMdu (hwZ nUZ_R hc1.le (by rw [cross2_self])),
     hbnd hz norm_nTZ hyB (hwZb nTZ_R (by rw [cross2_self]) hc3.le),
     hbnd hz norm_nIN hNb (hwNa nIN_R hc11.le (by rw [cross2_self])),
     hbnd hz norm_pc hLc (hwG nVG_R (by rw [cross2_self]) hc14.le),
     auto_tag_mem hM hsub hCp' hEp' hMdu hyB hyF hNb hLc hz hwZ hwZb hwMa hwNa hwG⟩⟩


private def LeavesLL (M : Set Plane) : Prop :=
  ∃ z ∈ M, ∃ tp ∈ ZG_TAGGED, tp.2 = 2 ∧ z ∉ exactPlaneSet tp.1

private def LeavesTop (M : Set Plane) : Prop :=
  ∃ z ∈ M, ∃ tp ∈ ZG_TAGGED, (tp.2 = 12 ∨ tp.2 = 13) ∧ z ∉ exactPlaneSet tp.1

private lemma covered_of_no_exit {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hLL : ¬ LeavesLL M) (hTop : ¬ LeavesTop M) : M ⊆ exactPolySet ZG_PLANES := by
  obtain ⟨_, _, _, _, _, hauto⟩ := auto_bounds hM hsub hCp hEp
  intro z hz p hp
  rw [ZG_PLANES, List.mem_map] at hp; obtain ⟨tp, htp, rfl⟩ := hp
  by_cases h2 : tp.2 = 2
  · by_contra hno; exact hLL ⟨z, hz, tp, htp, h2, hno⟩
  · by_cases h12 : tp.2 = 12
    · by_contra hno; exact hTop ⟨z, hz, tp, htp, Or.inl h12, hno⟩
    · by_cases h13 : tp.2 = 13
      · by_contra hno; exact hTop ⟨z, hz, tp, htp, Or.inr h13, hno⟩
      · exact (hauto z hz).2.2.2.2 tp htp h2 h12 h13

private lemma lower_left_gamma {M : Set Plane} (hM : IsOrbiform M) {d : ℝ}
    (hMdu : M_R d + u_R ∈ M) (hd_lt : d < -s0_R) {x : Plane} (hx : x ∈ M)
    (hxp : 1 / 2 ≤ dot2 (-p_R) x) : dot2 (Jvec f_R) (x - R0_R) < 0 := by
  obtain ⟨_, hly, hlf, hldet⟩ := ll_chord_ineqs
  have hcs := pf_pos
  set α := dot2 f_R (x - R0_R); set γ := dot2 (Jvec f_R) (x - R0_R)
  have hproj : 0 ≤ dot2 (-p_R) f_R * α + γ * dot2 (-p_R) (Jvec f_R) := by
    have h1 : 0 ≤ dot2 (-p_R) (x - R0_R) := by rw [dot2_sub_right, dot2_neg_p_R0 hcs.ne']; linarith
    have hd := ortho_decomp norm_f_R (x - R0_R)
    have h2 := congrArg (dot2 (-p_R)) hd
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right] at h2; linarith
  by_contra hgnn; push Not at hgnn
  have hld : 0 ≤ dot2 l_R (x - R0_R) := by
    have hd := ortho_decomp norm_f_R (x - R0_R)
    have h2 := congrArg (dot2 l_R) hd
    rw [dot2_add_right, dot2_smul_right, dot2_smul_right] at h2
    have h3 : 0 ≤ dot2 (-p_R) f_R * (α * dot2 l_R f_R + γ * dot2 l_R (Jvec f_R)) := by
      have hid : dot2 (-p_R) f_R * (α * dot2 l_R f_R + γ * dot2 l_R (Jvec f_R)) =
          (dot2 (-p_R) f_R * α + γ * dot2 (-p_R) (Jvec f_R)) * dot2 l_R f_R +
          γ * (dot2 l_R (Jvec f_R) * dot2 (-p_R) f_R - dot2 l_R f_R * dot2 (-p_R) (Jvec f_R)) := by ring
      nlinarith only [hid, hproj, hlf, hgnn, hldet]
    nlinarith only [h2, h3, hcs]
  have h1 := dot2_sub_le_one hM norm_l hx hMdu
  have hsp : x - (M_R d + u_R) = (x - R0_R) + l_R + (Zs_R - (M_R d + u_R)) := by simp only [l_R]; ring
  rw [hsp, dot2_add_right, dot2_add_right] at h1
  have hll : dot2 l_R l_R = 1 := by rw [dot2_self, norm_l, one_pow]
  have hzd : dot2 l_R (Zs_R - (M_R d + u_R)) = l_R.im * (-s0_R - d) := by
    simp only [dot2, Zs_R, M_R, u_R, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring
  nlinarith only [h1, hld, hll, hzd, hly, hd_lt]

private lemma lower_left_conseq {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hLL : LeavesLL M) :
    1 / 2 < hAng M (-5 * Real.pi / 6) ∧
    1 / 2 < hAng M (-5 * Real.pi / 6 - σ_R) ∧
    (∀ x ∈ M, 1 / 2 ≤ dot2 (-p_R) x → dot2 (Jvec f_R) (x - R0_R) < 0) ∧
    hAng M (-Real.pi / 6 - σ_R) < 1 / 2 := by
  obtain ⟨_, _, d, _, hMdu, hauto⟩ := auto_bounds hM hsub hCp hEp
  obtain ⟨z, hz, ⟨p, tg⟩, htp, rfl, hnot⟩ := hLL
  have hchk := List.all_eq_true.mp zg_tagged_ok (p, 2) htp
  simp only [checkZgTagged] at hchk
  obtain ⟨hzx, hzy⟩ := regHex_abs_re_im (hsub hz)
  have hnLLz : dLL_R < dot2 nLL_R z := by
    by_contra hle; push Not at hle; exact hnot (checkExactHalfPlane_sound nLL_in dLL_in hchk hzx hzy hle)
  obtain ⟨hzUZ, hzTZ, _, _, _⟩ := hauto z hz
  obtain ⟨_, _, _, _, _, hcrUT, hcrUL, hcrLT, _⟩ := cone_ineqs
  obtain ⟨hUZTe, hTZUe, he0T, he0C, hEmU, hEmT, hEmC, hUy, hTy, hCy, hTeU, hTeC⟩ := ll_ineqs
  obtain ⟨r, s, t, hr, hs, ht, hsum, hz_eq⟩ := in_tri_of_cut (W := CLL_R) hcrUT hcrUL.le hcrLT.le
    (dot2_arc_pt norm_nUZ) (lineInterR_dot_left hcrUT.ne')
    (dot2_arc_pt norm_nTZ) (lineInterR_dot_right hcrUT.ne')
    hUZTe hTZUe hzUZ hzTZ le_rfl dot2_nLL_Te.le hnLLz
  have hE0 : 1 / 2 < hAng M (-5 * Real.pi / 6) := by
    rw [hAng, ← e0_R_eq]
    exact lt_of_lt_of_le (tri_dot_pos hr hs ht hsum hz_eq he0C dot2_e0_Ue.ge he0T.le) (hM.dot2_le_supportFn _ hz)
  have hEm : 1 / 2 < hAng M (-5 * Real.pi / 6 - σ_R) := by
    rw [hAng, ← Eminus_R_eq]
    exact lt_of_lt_of_le (tri_dot_pos hr hs ht hsum hz_eq hEmC hEmU.le hEmT.le) (hM.dot2_le_supportFn _ hz)
  have hzy_lt : z.im < -s0_R := by
    have h := tri_dot_pos (m := (⟨0, -1⟩ : Plane)) (c := s0_R) hr hs ht hsum hz_eq
      (by simp only [dot2, zero_mul, neg_mul, one_mul, zero_add]; linarith only [hCy])
      (by simp only [dot2, zero_mul, neg_mul, one_mul, zero_add]; linarith only [hUy])
      (by simp only [dot2, zero_mul, neg_mul, one_mul, zero_add]; linarith only [hTy])
    simp only [dot2, zero_mul, neg_mul, one_mul, zero_add] at h; linarith only [h]
  have hTeZsz : 0 < dot2 (Te_R - Zs_R) (z - Te_R) := by
    have h := tri_dot_pos (m := Te_R - Zs_R) (c := dot2 (Te_R - Zs_R) Te_R) hr hs ht hsum hz_eq
      (by rw [dot2_sub_right] at hTeC; linarith only [hTeC])
      (by rw [dot2_sub_right] at hTeU; linarith only [hTeU]) le_rfl
    rw [dot2_sub_right]; linarith only [h]
  have hzZs : 1 < ‖z - Zs_R‖ ^ 2 := by
    have h1 : ‖Te_R - Zs_R‖ ^ 2 = 1 := by rw [norm_Te_sub_Zs, one_pow]
    rw [← dot2_self, show z - Zs_R = (z - Te_R) + (Te_R - Zs_R) by ring,
        dot2_add_left, dot2_add_right, dot2_add_right, dot2_comm (z - Te_R) (Te_R - Zs_R),
        dot2_self (z - Te_R), dot2_self (Te_R - Zs_R), h1]
    linarith only [sq_nonneg ‖z - Te_R‖, hTeZsz]
  have hd_lt : d < -s0_R := by
    by_contra hge; push Not at hge
    have hn1 : ‖z - (M_R d + u_R)‖ ^ 2 ≤ 1 := by
      have h := norm_sub_le_one hM hz hMdu; nlinarith only [h, norm_nonneg (z - (M_R d + u_R))]
    have hre : (z - (M_R d + u_R)).re = (z - Zs_R).re := by simp only [M_R, u_R, Zs_R, Complex.sub_re, Complex.add_re]; ring
    have him : (z - (M_R d + u_R)).im = (z - Zs_R).im - (d + s0_R) := by simp only [M_R, u_R, Zs_R, Complex.sub_im, Complex.add_im]; ring
    have hzim : (z - Zs_R).im < 0 := by simp [Zs_R]; linarith only [hzy_lt]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him] at hn1
    rw [Complex.sq_norm, Complex.normSq_apply] at hzZs
    nlinarith only [hn1, hzZs, hzim, hge]
  have hgam : ∀ x ∈ M, 1 / 2 ≤ dot2 (-p_R) x → dot2 (Jvec f_R) (x - R0_R) < 0 :=
    fun x hx hxp => lower_left_gamma hM hMdu hd_lt hx hxp
  have hCm : hAng M (-Real.pi / 6 - σ_R) < 1 / 2 := by
    have hFp_ge : 1 / 2 ≤ hAng M (5 * Real.pi / 6 + σ_R) := by
      have hcw := hM.hAng_add_pi (-Real.pi / 6 + σ_R)
      rw [show -Real.pi / 6 + σ_R + Real.pi = 5 * Real.pi / 6 + σ_R by ring] at hcw; linarith only [hcw, hCp]
    obtain ⟨x, hx, hxd, _⟩ := hM.exists_support_point (-p_R)
    have hxp : 1 / 2 ≤ dot2 (-p_R) x := by rw [hxd, neg_p_R_eq_Fp]; exact hFp_ge
    have hg := hgam x hx hxp
    have hfm := Fminus_dot_sub_Fplus (x - R0_R)
    have hR0_eq : dot2 (unitVec (5 * Real.pi / 6 - σ_R)) R0_R = dot2 (-p_R) R0_R := by
      have h := Fminus_dot_sub_Fplus R0_R
      have hJ0 : dot2 (Jvec f_R) R0_R = 0 := by rw [R0_R, dot2_smul_right, dot2_Jvec_self, mul_zero]
      rw [hJ0, mul_zero] at h; linarith only [h]
    rw [dot2_sub_right, dot2_sub_right] at hfm
    have hfm_gt : 1 / 2 < dot2 (unitVec (5 * Real.pi / 6 - σ_R)) x := by
      nlinarith only [hfm, hR0_eq, hxp, hg, ll_chord_ineqs.1]
    have hfm_s : 1 / 2 < hAng M (5 * Real.pi / 6 - σ_R) := lt_of_lt_of_le hfm_gt (hM.dot2_le_supportFn _ hx)
    have hcw := hM.hAng_add_pi (-Real.pi / 6 - σ_R)
    rw [show -Real.pi / 6 - σ_R + Real.pi = 5 * Real.pi / 6 - σ_R by ring] at hcw; linarith only [hcw, hfm_s]
  exact ⟨hE0, hEm, hgam, hCm⟩

private lemma top_conseq {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hCp : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hEp : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2)
    (hTop : LeavesTop M) :
    1 / 2 < hAng M (-Real.pi / 6 - σ_R) ∧
    1 / 2 < hAng M (Real.pi / 2 - σ_R) ∧
    ∃ z ∈ M, 0 < m0_R + dot2 gz_R (z - V_R) := by
  obtain ⟨_, c, _, hLc, _, hauto⟩ := auto_bounds hM hsub hCp hEp
  obtain ⟨z, hz, ⟨p, tg⟩, htp, htg, hnot⟩ := hTop
  have hchk := List.all_eq_true.mp zg_tagged_ok (p, tg) htp
  have hparts : checkExactArcPlane p QIv = true ∧ inConeIv p nINIv nVGIv = true ∧
      (v2Dot (v2Exact p) I0Iv).2 ≤ p.2.2 ∧ (v2Dot (v2Exact p) VIv).2 ≤ p.2.2 := by
    rcases htg with rfl | rfl <;>
      · simp only [checkZgTagged, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩
  obtain ⟨_, _, hzIN, hzVG, _⟩ := hauto z hz
  simp only [inConeIv, Bool.and_eq_true, decide_eq_true_eq] at hparts
  have hcrIV := cross_nIN_nVG_pos
  have hc1 : 0 ≤ cross2 nIN_R (planeVec p) := nonneg_of_inIv (inIv_v2Cross nIN_in (planeVec_inVec2 p)) hparts.2.1.1
  have hc2 : 0 ≤ cross2 (planeVec p) nVG_R := nonneg_of_inIv (inIv_v2Cross (planeVec_inVec2 p) nVG_in) hparts.2.1.2
  have hpI0 : dot2 (planeVec p) I0_R ≤ planeOff p := le_planeOff_of_inIv (inIv_v2Dot (planeVec_inVec2 p) I0_in) hparts.2.2.1
  have hpV : dot2 (planeVec p) V_R ≤ planeOff p := le_planeOff_of_inIv (inIv_v2Dot (planeVec_inVec2 p) V_in) hparts.2.2.2
  have hpz : planeOff p < dot2 (planeVec p) z := by by_contra hle; push Not at hle; exact hnot hle
  obtain ⟨hINV, hVGI, hAmI, hAmV, hAmW, hqkI, hqkV, hqkW⟩ := top_ineqs
  obtain ⟨_, _, _, _, hm0, hphiI, hphiW⟩ := dual_ineqs
  obtain ⟨r, s, t, hr, hs, ht, hsum, hz_eq⟩ := in_tri_of_cut (W := WA_R) hcrIV hc1 hc2
    (dot2_arc_pt norm_nIN) (lineInterR_dot_left hcrIV.ne')
    (dot2_arc_pt norm_pc) (lineInterR_dot_right hcrIV.ne')
    hINV hVGI hzIN hzVG hpI0 hpV hpz
  have hphi_z : 0 < m0_R + dot2 gz_R (z - V_R) := by
    have h := tri_dot_pos (m := gz_R) (c := dot2 gz_R V_R - m0_R) hr hs ht hsum hz_eq
      (by rw [dot2_sub_right] at hphiW; linarith only [hphiW])
      (by rw [dot2_sub_right] at hphiI; linarith only [hphiI]) (by linarith only [hm0])
    rw [dot2_sub_right]; linarith only [h]
  have hAm : 1 / 2 < hAng M (Real.pi / 2 - σ_R) := by
    rw [hAng, ← Aminus_R_eq]
    exact lt_of_lt_of_le (tri_dot_pos hr hs ht hsum hz_eq hAmW hAmI.le hAmV.le) (hM.dot2_le_supportFn _ hz)
  have hzQ : 1 < ‖z - Q_R‖ := by
    by_contra hle; push Not at hle; exact hnot (checkExactArcPlane_sound Q_in hparts.1 hle)
  have hqk_z : 0 < dot2 k_R (z - Q_R) := by
    have h := tri_dot_pos (m := k_R) (c := dot2 k_R Q_R) hr hs ht hsum hz_eq
      (by rw [dot2_comm, dot2_sub_right] at hqkW; linarith only [hqkW])
      (by rw [dot2_comm, dot2_sub_right] at hqkI; linarith only [hqkI])
      (by rw [dot2_comm, dot2_sub_right] at hqkV; linarith only [hqkV])
    rw [dot2_sub_right]; linarith only [h]
  have hc_gt : a_R < c := by
    by_contra hle; push Not at hle
    have hn1 : ‖z - L_R c‖ ^ 2 ≤ 1 := by
      have h := norm_sub_le_one hM hz hLc; nlinarith only [h, norm_nonneg (z - L_R c)]
    have hsp : z - L_R c = (z - Q_R) + (a_R - c) • k_R := by rw [Q_R]; simp only [L_R]; module
    have hk1 : dot2 k_R k_R = 1 := by rw [dot2_self, norm_k_R, one_pow]
    have hzQ2 : 1 < ‖z - Q_R‖ ^ 2 := by nlinarith only [hzQ]
    rw [hsp, ← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
        dot2_smul_right, dot2_smul_left, dot2_smul_right, dot2_smul_left,
        dot2_comm (z - Q_R) k_R, dot2_self (z - Q_R), hk1] at hn1
    nlinarith only [hn1, hzQ2, hqk_z, hle, sq_nonneg (a_R - c)]
  have hCm : 1 / 2 < hAng M (-Real.pi / 6 - σ_R) := by
    rw [hAng, ← Cminus_R_eq]
    refine lt_of_lt_of_le ?_ (hM.dot2_le_supportFn _ hLc)
    rw [Cminus_R, dot2_neg_left, dot2_S_R_left, S_R_L]
    have h : -dot2 p_R (M_R c) - dot2 (-p_R) Ma_R = -(c - a_R) * p_R.im := by
      simp only [dot2, M_R, Ma_R, Complex.neg_re, Complex.neg_im]; ring
    rw [dot2_neg_p_Ma] at h; nlinarith only [h, hc_gt, sprague_ineqs.1]
  exact ⟨hCm, hAm, z, hz, hphi_z⟩


private lemma hAng_eq_of_mod_two_pi {M : Set Plane} {α β : ℝ} (k : ℤ) (h : α = β + k * (2 * Real.pi)) :
    hAng M α = hAng M β := by
  unfold hAng; congr 1; rw [h]
  apply Complex.ext <;> simp [unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma hAng_opp {M : Set Plane} (hM : IsOrbiform M) {α β : ℝ} (k : ℤ)
    (h : α + Real.pi = β + k * (2 * Real.pi)) : hAng M α + hAng M β = 1 := by
  rw [← hAng_eq_of_mod_two_pi k h]; exact hM.hAng_add_pi α

private lemma choose_rot_Cp_Ep {M : Set Plane} (hM : IsOrbiform M) :
    ∃ k : ℤ, hAng (rotIso (k * (Real.pi / 3)) '' M) (-Real.pi / 6 + σ_R) ≤ 1 / 2 ∧
             hAng (rotIso (k * (Real.pi / 3)) '' M) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
  by_cases h1 : hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2 ∧ hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2
  · refine ⟨0, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · rw [hAng_eq_of_mod_two_pi (β := -Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h1.1
    · rw [hAng_eq_of_mod_two_pi (β := -5 * Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h1.2
  by_cases h2 : hAng M (Real.pi / 2 + σ_R) ≤ 1 / 2 ∧ hAng M (-Real.pi / 6 + σ_R) ≤ 1 / 2
  · refine ⟨-2, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · rw [hAng_eq_of_mod_two_pi (β := Real.pi / 2 + σ_R) 0 (by push_cast; ring)]; exact h2.1
    · rw [hAng_eq_of_mod_two_pi (β := -Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h2.2
  by_cases h3 : hAng M (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 ∧ hAng M (Real.pi / 2 + σ_R) ≤ 1 / 2
  · refine ⟨2, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · rw [hAng_eq_of_mod_two_pi (β := -5 * Real.pi / 6 + σ_R) 0 (by push_cast; ring)]; exact h3.1
    · rw [hAng_eq_of_mod_two_pi (β := Real.pi / 2 + σ_R) (-1) (by push_cast; ring)]; exact h3.2
  have hopp : ∀ α β : ℝ, (m : ℤ) → α + Real.pi = β + m * (2 * Real.pi) →
      1 / 2 < hAng M α → hAng M β ≤ 1 / 2 := fun α β m hm hgt => by linarith [hAng_opp hM m hm]
  rcases lt_or_ge (1 / 2) (hAng M (-Real.pi / 6 + σ_R)) with hCgt | hCle
  · rcases lt_or_ge (1 / 2) (hAng M (-5 * Real.pi / 6 + σ_R)) with hEgt | hEle
    · refine ⟨3, ?_, ?_⟩ <;> rw [hM.hAng_rot]
      · exact hopp (-Real.pi / 6 + σ_R) _ 1 (by push_cast; ring) hCgt
      · exact hopp (-5 * Real.pi / 6 + σ_R) _ 1 (by push_cast; ring) hEgt
    · have hAgt : 1 / 2 < hAng M (Real.pi / 2 + σ_R) := by by_contra h; push Not at h; exact h3 ⟨hEle, h⟩
      refine ⟨1, ?_, ?_⟩ <;> rw [hM.hAng_rot]
      · exact hopp (Real.pi / 2 + σ_R) _ 1 (by push_cast; ring) hAgt
      · exact hopp (-Real.pi / 6 + σ_R) _ 1 (by push_cast; ring) hCgt
  · have hEgt : 1 / 2 < hAng M (-5 * Real.pi / 6 + σ_R) := by by_contra h; push Not at h; exact h1 ⟨hCle, h⟩
    have hAgt : 1 / 2 < hAng M (Real.pi / 2 + σ_R) := by by_contra h; push Not at h; exact h2 ⟨h, hCle⟩
    refine ⟨-1, ?_, ?_⟩ <;> rw [hM.hAng_rot]
    · exact hopp (-5 * Real.pi / 6 + σ_R) _ 0 (by push_cast; ring) hEgt
    · exact hopp (Real.pi / 2 + σ_R) _ 1 (by push_cast; ring) hAgt

private lemma cos_five_pi_div_three : Real.cos (2 * (5 * Real.pi / 6)) = 1 / 2 := by
  rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, cos_two_pi_div_three, neg_neg]

private lemma sin_five_pi_div_three : Real.sin (2 * (5 * Real.pi / 6)) = -(Real.sqrt 3 / 2) := by
  rw [show 2 * (5 * Real.pi / 6) = 2 * Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, sin_two_pi_div_three]

private lemma refl_f_dot_Jf (x : Plane) :
    dot2 (Jvec f_R) (reflIso (5 * Real.pi / 6) x) = -dot2 (Jvec f_R) x := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot2, Jvec, f_R, r3h, reflIso_apply, unitVec, cos_five_pi_div_three, sin_five_pi_div_three,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring_nf; rw [hs]; ring

private lemma refl_f_fix_R0 : reflIso (5 * Real.pi / 6) R0_R = R0_R := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [R0_R, f_R, r3h, reflIso_apply, unitVec, cos_five_pi_div_three, sin_five_pi_div_three,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · simp only [R0_R, f_R, r3h, reflIso_apply, unitVec, cos_five_pi_div_three, sin_five_pi_div_three,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring_nf; rw [hs]; ring

private lemma refl_f_sub (x y : Plane) :
    reflIso (5 * Real.pi / 6) x - reflIso (5 * Real.pi / 6) y = reflIso (5 * Real.pi / 6) (x - y) := by
  simp only [reflIso_apply, map_sub, mul_sub]

private lemma place_balanced {M : Set Plane} (hM : IsOrbiform M) (hsub : M ⊆ regHex)
    (hbal : hexDev M (-δ_R) * hexDev M δ_R ≤ 0) :
    Covers (exactPolySet ZG_PLANES) M := by
  obtain ⟨k, hCp0, hEp0⟩ := choose_rot_Cp_Ep hM
  set g0 := rotIso ((k : ℝ) * (Real.pi / 3))
  set O := g0 '' M
  have hO : IsOrbiform O := hM.image_isometry g0
  have hOsub : O ⊆ regHex := by rintro _ ⟨x, hx, rfl⟩; exact rotIso_k_pi_div_three_regHex k (hsub hx)
  have hObal : hexDev O (-δ_R) * hexDev O δ_R ≤ 0 := by
    rw [IsOrbiform.hexDev_rot_k hM k δ_R]; exact hbal
  have done_of : ∀ g : Plane ≃ᵢ Plane, g '' O ⊆ exactPolySet ZG_PLANES → Covers (exactPolySet ZG_PLANES) M :=
    fun g hg => ⟨g0.trans g, by rintro _ ⟨x, hx, rfl⟩; exact hg ⟨g0 x, ⟨x, hx, rfl⟩, rfl⟩⟩
  by_cases hLL : LeavesLL O
  · obtain ⟨hE0, hEm, hgam, hCm⟩ := lower_left_conseq hO hOsub hCp0 hEp0 hLL
    by_cases hAm : hAng O (Real.pi / 2 - σ_R) ≤ 1 / 2
    · set g1 := reflIso (5 * Real.pi / 6)
      have h1 : IsOrbiform (g1 '' O) := hO.image_isometry g1
      have h1sub : g1 '' O ⊆ regHex := by
        rintro _ ⟨x, hx, rfl⟩
        change reflIso (5 * Real.pi / 6) x ∈ regHex
        rw [show (5 * Real.pi / 6 : ℝ) = ((5 : ℤ) : ℝ) * (Real.pi / 6) by push_cast; ring]
        exact reflIso_k_pi_div_six_regHex 5 (hOsub hx)
      have h1Cp : hAng (g1 '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl, hAng_eq_of_mod_two_pi (β := -Real.pi / 6 - σ_R) 1 (by push_cast; ring)]; exact hCm.le
      have h1Ep : hAng (g1 '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl, hAng_eq_of_mod_two_pi (β := Real.pi / 2 - σ_R) 1 (by push_cast; ring)]; exact hAm
      have h1Cm : hAng (g1 '' O) (-Real.pi / 6 - σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl, hAng_eq_of_mod_two_pi (β := -Real.pi / 6 + σ_R) 1 (by push_cast; ring)]; exact hCp0
      refine done_of g1 (covered_of_no_exit h1 h1sub h1Cp h1Ep ?_ ?_)
      · intro h1LL
        have h1gam := (lower_left_conseq h1 h1sub h1Cp h1Ep h1LL).2.2.1
        obtain ⟨x, hx, hxd, _⟩ := hO.exists_support_point (-p_R)
        have hFp_ge : 1 / 2 ≤ hAng O (5 * Real.pi / 6 + σ_R) := by
          linarith [hAng_opp hO (α := -Real.pi / 6 + σ_R) (β := 5 * Real.pi / 6 + σ_R) 0 (by ring)]
        have hxp : 1 / 2 ≤ dot2 (-p_R) x := by rw [hxd, neg_p_R_eq_Fp]; exact hFp_ge
        have hgx := hgam x hx hxp
        have h1x : 1 / 2 ≤ dot2 (-p_R) (g1 x) := by
          rw [neg_p_R_eq_Fp, dot2_unitVec_reflIso,
              show 2 * (5 * Real.pi / 6) - (5 * Real.pi / 6 + σ_R) = 5 * Real.pi / 6 - σ_R by ring]
          have hfm := Fminus_dot_sub_Fplus (x - R0_R)
          have hR0 : dot2 (unitVec (5 * Real.pi / 6 - σ_R)) R0_R = dot2 (-p_R) R0_R := by
            have h := Fminus_dot_sub_Fplus R0_R
            have hJ0 : dot2 (Jvec f_R) R0_R = 0 := by rw [R0_R, dot2_smul_right, dot2_Jvec_self, mul_zero]
            rw [hJ0, mul_zero] at h; linarith only [h]
          rw [dot2_sub_right, dot2_sub_right] at hfm
          nlinarith only [hfm, hR0, hxp, hgx, ll_chord_ineqs.1]
        have hgx1 := h1gam (g1 x) ⟨x, hx, rfl⟩ h1x
        rw [← refl_f_fix_R0, refl_f_sub, refl_f_dot_Jf] at hgx1; linarith
      · intro h1Top; linarith [(top_conseq h1 h1sub h1Cp h1Ep h1Top).1]
    · push Not at hAm
      by_cases hAp : hAng O (Real.pi / 2 + σ_R) ≤ 1 / 2
      · set g1 := rotIso (2 * Real.pi / 3)
        have h1 : IsOrbiform (g1 '' O) := hO.image_isometry g1
        have h1sub : g1 '' O ⊆ regHex := by
          rintro _ ⟨x, hx, rfl⟩
          change rotIso (2 * Real.pi / 3) x ∈ regHex
          rw [show (2 * Real.pi / 3 : ℝ) = ((2 : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring]
          exact rotIso_k_pi_div_three_regHex 2 (hOsub hx)
        have h1Cp : hAng (g1 '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_rot, show -Real.pi / 6 + σ_R - 2 * Real.pi / 3 = -5 * Real.pi / 6 + σ_R by ring]; exact hEp0
        have h1Ep : hAng (g1 '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_rot, hAng_eq_of_mod_two_pi (β := Real.pi / 2 + σ_R) (-1) (by push_cast; ring)]; exact hAp
        have h1Cm : 1 / 2 < hAng (g1 '' O) (-Real.pi / 6 - σ_R) := by
          rw [hO.hAng_rot, show -Real.pi / 6 - σ_R - 2 * Real.pi / 3 = -5 * Real.pi / 6 - σ_R by ring]; exact hEm
        have h1Am : hAng (g1 '' O) (Real.pi / 2 - σ_R) < 1 / 2 := by
          rw [hO.hAng_rot, show Real.pi / 2 - σ_R - 2 * Real.pi / 3 = -Real.pi / 6 - σ_R by ring]; exact hCm
        refine done_of g1 (covered_of_no_exit h1 h1sub h1Cp h1Ep ?_ ?_)
        · intro h1LL; linarith [(lower_left_conseq h1 h1sub h1Cp h1Ep h1LL).2.2.2]
        · intro h1Top; linarith [(top_conseq h1 h1sub h1Cp h1Ep h1Top).2.1]
      · push Not at hAp
        set g1 := reflIso (2 * Real.pi / 3)
        have h1 : IsOrbiform (g1 '' O) := hO.image_isometry g1
        have h1sub : g1 '' O ⊆ regHex := by
          rintro _ ⟨x, hx, rfl⟩
          change reflIso (2 * Real.pi / 3) x ∈ regHex
          rw [show (2 * Real.pi / 3 : ℝ) = ((4 : ℤ) : ℝ) * (Real.pi / 6) by push_cast; ring]
          exact reflIso_k_pi_div_six_regHex 4 (hOsub hx)
        have h1Cp : hAng (g1 '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := Real.pi / 2 - σ_R) (β := 2 * (2 * Real.pi / 3) - (-Real.pi / 6 + σ_R)) 0 (by ring)]
        have h1Ep : hAng (g1 '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := -5 * Real.pi / 6 - σ_R) (β := 2 * (2 * Real.pi / 3) - (-5 * Real.pi / 6 + σ_R)) (-1) (by push_cast; ring)]
        have h1E0 : hAng (g1 '' O) (-5 * Real.pi / 6) < 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := -5 * Real.pi / 6) (β := 2 * (2 * Real.pi / 3) - -5 * Real.pi / 6) (-1) (by push_cast; ring)]
        have h1Cm : hAng (g1 '' O) (-Real.pi / 6 - σ_R) < 1 / 2 := by
          rw [hO.hAng_refl]
          linarith [hAng_opp hO (α := Real.pi / 2 + σ_R) (β := 2 * (2 * Real.pi / 3) - (-Real.pi / 6 - σ_R)) 0 (by ring)]
        refine done_of g1 (covered_of_no_exit h1 h1sub h1Cp h1Ep ?_ ?_)
        · intro h1LL; linarith [(lower_left_conseq h1 h1sub h1Cp h1Ep h1LL).1]
        · intro h1Top; linarith [(top_conseq h1 h1sub h1Cp h1Ep h1Top).1]
  · by_cases hTop : LeavesTop O
    · obtain ⟨hCm, hAm, x, hx, hphi_x⟩ := top_conseq hO hOsub hCp0 hEp0 hTop
      set gS := reflIso (Real.pi / 3)
      have hS : IsOrbiform (gS '' O) := hO.image_isometry gS
      have hSsub : gS '' O ⊆ regHex := by rintro _ ⟨u, hu, rfl⟩; exact reflIso_pi_div_three_regHex (hOsub hu)
      have hSCp : hAng (gS '' O) (-Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl]
        linarith [hAng_opp hO (α := -Real.pi / 6 - σ_R) (β := 2 * (Real.pi / 3) - (-Real.pi / 6 + σ_R)) 0 (by ring)]
      have hSEp : hAng (gS '' O) (-5 * Real.pi / 6 + σ_R) ≤ 1 / 2 := by
        rw [hO.hAng_refl]
        linarith [hAng_opp hO (α := Real.pi / 2 - σ_R) (β := 2 * (Real.pi / 3) - (-5 * Real.pi / 6 + σ_R)) 0 (by ring)]
      have hSCm : 1 / 2 ≤ hAng (gS '' O) (-Real.pi / 6 - σ_R) := by
        rw [hO.hAng_refl]
        linarith [hAng_opp hO (α := -Real.pi / 6 + σ_R) (β := 2 * (Real.pi / 3) - (-Real.pi / 6 - σ_R)) 0 (by ring)]
      refine done_of gS (covered_of_no_exit hS hSsub hSCp hSEp ?_ ?_)
      · intro hSLL; linarith [(lower_left_conseq hS hSsub hSCp hSEp hSLL).2.2.2]
      · intro hSTop
        obtain ⟨_, _, y, hy, hphi_y⟩ := top_conseq hS hSsub hSCp hSEp hSTop
        have hSy : S_R y ∈ O := by obtain ⟨u, hu, rfl⟩ := hy; change S_R (S_R u) ∈ O; rwa [S_R_invol]
        have hSx : S_R x ∈ gS '' O := ⟨x, hx, rfl⟩
        have hpos1 : 0 < hexDev O δ_R := lt_of_lt_of_le hphi_y (single_point_dual hO hOsub hSy)
        have hpos2 : 0 < hexDev (gS '' O) δ_R := lt_of_lt_of_le hphi_x (single_point_dual hS hSsub hSx)
        rw [IsOrbiform.hexDev_refl60 hO] at hpos2
        nlinarith only [hpos1, hpos2, hObal]
    · exact ⟨g0, covered_of_no_exit hO hOsub hCp0 hEp0 hLL hTop⟩

theorem universal_cover_zeroGamma : IsConvexUniversalCover (exactPolySet ZG_PLANES) := by
  refine ⟨convex_exactPolySet ZG_PLANES, fun S hS => ?_⟩
  obtain ⟨M, hSM, hM⟩ := exists_orbiform_superset hS
  obtain ⟨g, hsub, hbal⟩ := IsOrbiform.exists_balanced_in_regHex hM δ_R_pos δ_R_lt
  obtain ⟨g', hg'⟩ := place_balanced (hM.image_isometry g) hsub hbal
  exact ⟨g.trans g', fun z ⟨x, hx, hxz⟩ => hg' ⟨g x, ⟨x, hSM hx, rfl⟩, hxz⟩⟩

end C13b.ZG

namespace C13b

theorem c13b_zeroGamma_ub_proof :
    lebesgueUniversalCoverConst < ENNReal.ofReal (16881627 / 20000000 : ℝ) ∧
    ∃ K : Set Plane, IsConvexUniversalCover K ∧
      volume K < ENNReal.ofReal (16881627 / 20000000 : ℝ) := by
  have hcov := ZG.universal_cover_zeroGamma
  have hvol : volume (exactPolySet ZG.ZG_PLANES) < ENNReal.ofReal (16881627 / 20000000 : ℝ) :=
    exactPoly_volume_lt ZG.zg_area_ok
  exact ⟨lt_of_le_of_lt (lebesgueUniversalCoverConst_le_of_cover hcov) hvol,
    exactPolySet ZG.ZG_PLANES, hcov, hvol⟩

end C13b
