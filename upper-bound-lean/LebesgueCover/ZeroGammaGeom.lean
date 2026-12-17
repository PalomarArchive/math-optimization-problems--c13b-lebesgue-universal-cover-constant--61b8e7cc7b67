module

public import LebesgueCover.IntervalSound
public import LebesgueCover.ZeroGammaData
public import LebesgueCover.ConstantWidth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv


@[expose] public section

open Real Complex

namespace C13b.ZG


noncomputable def Jvec (z : Plane) : Plane := ⟨-z.im, z.re⟩

@[simp] lemma Jvec_re (z : Plane) : (Jvec z).re = -z.im := rfl
@[simp] lemma Jvec_im (z : Plane) : (Jvec z).im = z.re := rfl

lemma norm_Jvec (z : Plane) : ‖Jvec z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
  simp [Jvec]; ring

lemma dot2_Jvec_left (u v : Plane) : dot2 (Jvec u) v = cross2 u v := by
  simp [dot2, cross2, Jvec]; ring

lemma dot2_Jvec_self (u : Plane) : dot2 (Jvec u) u = 0 := by
  simp [dot2, Jvec]; ring

lemma dot2_Jvec_Jvec (u v : Plane) : dot2 (Jvec u) (Jvec v) = dot2 u v := by
  simp [dot2, Jvec]; ring

lemma cross2_Jvec_left (u v : Plane) : cross2 (Jvec u) v = -dot2 u v := by
  simp [cross2, dot2, Jvec]; ring

lemma ortho_decomp {e : Plane} (he : ‖e‖ = 1) (z : Plane) :
    z = dot2 e z • e + dot2 (Jvec e) z • Jvec e := by
  have h1 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) he
    rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, dot2, Jvec]
    linear_combination -z.re * h1
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, dot2, Jvec]
    linear_combination -z.im * h1

noncomputable def S_R (z : Plane) : Plane := reflIso (Real.pi / 3) z

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma S_R_re (z : Plane) : (S_R z).re = -z.re / 2 + z.im * (Real.sqrt 3 / 2) := by
  rw [S_R, reflIso_apply, show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring]
  simp only [Complex.mul_re, unitVec, Complex.conj_re, Complex.conj_im,
    cos_two_pi_div_three, sin_two_pi_div_three]
  ring

lemma S_R_im (z : Plane) : (S_R z).im = z.re * (Real.sqrt 3 / 2) + z.im / 2 := by
  rw [S_R, reflIso_apply, show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring]
  simp only [Complex.mul_im, unitVec, Complex.conj_re, Complex.conj_im,
    cos_two_pi_div_three, sin_two_pi_div_three]
  ring

lemma S_R_invol (z : Plane) : S_R (S_R z) = z := (reflIso (Real.pi / 3)).left_inv z

lemma dot2_S_R (x y : Plane) : dot2 (S_R x) (S_R y) = dot2 x y := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot2, S_R_re, S_R_im]
  ring_nf; rw [hs]; ring

lemma dot2_S_R_left (x y : Plane) : dot2 (S_R x) y = dot2 x (S_R y) := by
  conv_lhs => rw [← S_R_invol y]
  exact dot2_S_R x (S_R y)

lemma S_R_unitVec (θ : ℝ) : S_R (unitVec θ) = unitVec (2 * Real.pi / 3 - θ) := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, unitVec, Real.cos_sub, Real.sin_sub,
    cos_two_pi_div_three, sin_two_pi_div_three] <;> ring

lemma S_R_add (x y : Plane) : S_R (x + y) = S_R x + S_R y := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, Complex.add_re, Complex.add_im] <;> ring

lemma S_R_neg (x : Plane) : S_R (-x) = -S_R x := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, Complex.neg_re, Complex.neg_im] <;> ring

lemma S_R_smul (c : ℝ) (x : Plane) : S_R (c • x) = c • S_R x := by
  apply Complex.ext <;> simp only [S_R_re, S_R_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring


noncomputable def r3h : ℝ := Real.sqrt 3 / 2

noncomputable def u_R : Plane := ⟨1, 0⟩
noncomputable def v_R : Plane := ⟨1 / 2, r3h⟩
noncomputable def w_R : Plane := ⟨-(1 / 2), r3h⟩
noncomputable def j_R : Plane := Jvec v_R
noncomputable def k_R : Plane := -Jvec w_R

lemma u_R_eq_unitVec : u_R = unitVec 0 := by
  apply Complex.ext <;> simp [u_R, unitVec]
lemma v_R_eq_unitVec : v_R = unitVec (Real.pi / 3) := by
  apply Complex.ext <;> simp [v_R, r3h, unitVec, Real.cos_pi_div_three, Real.sin_pi_div_three]
lemma w_R_eq_unitVec : w_R = unitVec (2 * Real.pi / 3) := by
  apply Complex.ext <;> simp [w_R, r3h, unitVec, cos_two_pi_div_three, sin_two_pi_div_three]
lemma neg_u_R_eq_unitVec : -u_R = unitVec Real.pi := by
  apply Complex.ext <;> simp [u_R, unitVec]
lemma neg_v_R_eq_unitVec : -v_R = unitVec (-2 * Real.pi / 3) := by
  rw [v_R_eq_unitVec, ← unitVec_add_pi]
  have h : Real.pi / 3 + Real.pi = -2 * Real.pi / 3 + 2 * Real.pi := by ring
  apply Complex.ext <;> simp [unitVec, h]
lemma neg_w_R_eq_unitVec : -w_R = unitVec (-Real.pi / 3) := by
  rw [w_R_eq_unitVec, ← unitVec_add_pi]
  have h : 2 * Real.pi / 3 + Real.pi = -Real.pi / 3 + 2 * Real.pi := by ring
  apply Complex.ext <;> simp [unitVec, h]

lemma norm_u_R : ‖u_R‖ = 1 := u_R_eq_unitVec ▸ norm_unitVec 0
lemma norm_v_R : ‖v_R‖ = 1 := v_R_eq_unitVec ▸ norm_unitVec _
lemma norm_w_R : ‖w_R‖ = 1 := w_R_eq_unitVec ▸ norm_unitVec _
lemma norm_j_R : ‖j_R‖ = 1 := by rw [j_R, norm_Jvec, norm_v_R]
lemma norm_k_R : ‖k_R‖ = 1 := by rw [k_R, norm_neg, norm_Jvec, norm_w_R]

lemma dot2_v_j : dot2 v_R j_R = 0 := by simp [dot2, v_R, j_R, Jvec]; ring
lemma dot2_w_k : dot2 w_R k_R = 0 := by simp [dot2, w_R, k_R, Jvec]; ring

noncomputable def M_R (d : ℝ) : Plane := ⟨-(1 / 2), d⟩
noncomputable def N_R (b : ℝ) : Plane := (-(1 / 2 : ℝ)) • v_R + b • j_R
noncomputable def L_R (c : ℝ) : Plane := (-(1 / 2 : ℝ)) • w_R + c • k_R

lemma S_R_M (d : ℝ) : S_R (M_R d) = L_R d := by
  apply Complex.ext <;> simp [M_R, L_R, w_R, k_R, Jvec, r3h, S_R_re, S_R_im] <;> ring

lemma S_R_L (c : ℝ) : S_R (L_R c) = M_R c := by rw [← S_R_M, S_R_invol]

lemma S_R_N (b : ℝ) : S_R (N_R b) = N_R (-b) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> (simp only [N_R, v_R, j_R, Jvec, r3h, S_R_re, S_R_im,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring_nf; rw [hs]; ring)

noncomputable def D_R (c : ℝ) : ℝ :=
  (L_R c).im + Real.sqrt (1 - ((L_R c).re + 1 / 2) ^ 2)

noncomputable def meetR (m l : Plane) : Plane :=
  let h := l - m
  (1 / 2 : ℝ) • (m + l) + Real.sqrt (1 / dot2 h h - 1 / 4) • Jvec h

noncomputable def halfAngleR (m : ℝ) : Plane :=
  ⟨(1 - m ^ 2) / (1 + m ^ 2), 2 * m / (1 + m ^ 2)⟩

noncomputable def lineInterR (n1 : Plane) (d1 : ℝ) (n2 : Plane) (d2 : ℝ) : Plane :=
  let dt := cross2 n1 n2
  ⟨(d1 * n2.im - d2 * n1.im) / dt, (n1.re * d2 - n2.re * d1) / dt⟩

lemma lineInterR_dot_left {n1 n2 : Plane} {d1 d2 : ℝ} (h : cross2 n1 n2 ≠ 0) :
    dot2 n1 (lineInterR n1 d1 n2 d2) = d1 := by
  simp only [dot2, lineInterR, cross2] at h ⊢; field_simp; ring

lemma lineInterR_dot_right {n1 n2 : Plane} {d1 d2 : ℝ} (h : cross2 n1 n2 ≠ 0) :
    dot2 n2 (lineInterR n1 d1 n2 d2) = d2 := by
  simp only [dot2, lineInterR, cross2] at h ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]; ring

lemma norm_meetR_left {m l : Plane} (hh : 0 < dot2 (l - m) (l - m))
    (hr : 0 ≤ 1 / dot2 (l - m) (l - m) - 1 / 4) : ‖meetR m l - m‖ = 1 := by
  set h := l - m
  set s := Real.sqrt (1 / dot2 h h - 1 / 4)
  have hs2 : s ^ 2 = 1 / dot2 h h - 1 / 4 := Real.sq_sqrt hr
  have hsq : ‖meetR m l - m‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (meetR m l - m).re = h.re / 2 - s * h.im := by
      simp [meetR, h, s, Jvec]; ring
    have him : (meetR m l - m).im = h.im / 2 + s * h.re := by
      simp [meetR, h, s, Jvec]; ring
    rw [hre, him]
    have hd : h.re * h.re + h.im * h.im = dot2 h h := rfl
    have h2 : (1 / 4 + s ^ 2) * dot2 h h = 1 := by rw [hs2]; field_simp [hh.ne']; ring
    nlinarith
  nlinarith [norm_nonneg (meetR m l - m)]

lemma norm_meetR_right {m l : Plane} (hh : 0 < dot2 (l - m) (l - m))
    (hr : 0 ≤ 1 / dot2 (l - m) (l - m) - 1 / 4) : ‖meetR m l - l‖ = 1 := by
  set h := l - m
  set s := Real.sqrt (1 / dot2 h h - 1 / 4)
  have hs2 : s ^ 2 = 1 / dot2 h h - 1 / 4 := Real.sq_sqrt hr
  have hsq : ‖meetR m l - l‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (meetR m l - l).re = -h.re / 2 - s * h.im := by
      simp [meetR, h, s, Jvec]; ring
    have him : (meetR m l - l).im = -h.im / 2 + s * h.re := by
      simp [meetR, h, s, Jvec]; ring
    rw [hre, him]
    have hd : h.re * h.re + h.im * h.im = dot2 h h := rfl
    have h2 : (1 / 4 + s ^ 2) * dot2 h h = 1 := by rw [hs2]; field_simp [hh.ne']; ring
    nlinarith
  nlinarith [norm_nonneg (meetR m l - l)]

lemma unitVec_two_arctan (m : ℝ) : unitVec (2 * Real.arctan m) = halfAngleR m := by
  have hd : 0 < 1 + m ^ 2 := by positivity
  have hsq : Real.sqrt (1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt hd.le
  apply Complex.ext
  · simp only [unitVec, halfAngleR, Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow, hsq]
    field_simp [hd.ne']; ring
  · simp only [unitVec, halfAngleR, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have : m / Real.sqrt (1 + m ^ 2) * (1 / Real.sqrt (1 + m ^ 2)) = m / (Real.sqrt (1 + m ^ 2) ^ 2) := by ring
    rw [mul_assoc, this, hsq]; ring

lemma norm_halfAngleR (m : ℝ) : ‖halfAngleR m‖ = 1 := by
  rw [← unitVec_two_arctan]; exact norm_unitVec _

lemma halfAngleR_neg (m : ℝ) : halfAngleR (-m) = ⟨(halfAngleR m).re, -(halfAngleR m).im⟩ := by
  apply Complex.ext <;> simp [halfAngleR]; ring


noncomputable def a_R : ℝ := 251 / 2000
noncomputable def bV_R : ℝ := -37033 / 1000000
noncomputable def t_R : ℝ := 13 / 250
noncomputable def δ_R : ℝ := 2 * Real.arctan t_R
noncomputable def ψ_R : ℝ := 2 * Real.arctan (2 * a_R)
noncomputable def σ_R : ℝ := Real.pi / 6 - ψ_R

lemma δ_R_pos : 0 < δ_R := by
  unfold δ_R t_R
  exact mul_pos two_pos (Real.arctan_pos.mpr (by norm_num))

lemma δ_R_lt : δ_R < Real.pi / 6 := by
  unfold δ_R t_R
  suffices h : Real.arctan (13 / 250 : ℝ) < Real.pi / 12 by linarith
  rw [← Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 12)
      (by linarith [Real.pi_pos] : Real.pi / 12 < Real.pi / 2)]
  apply Real.arctan_strictMono
  have ht0 : 0 < Real.tan (Real.pi / 12) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2 : Real.tan (Real.pi / 6) = 2 * Real.tan (Real.pi / 12) / (1 - Real.tan (Real.pi / 12) ^ 2) := by
    rw [← Real.tan_two_mul, show 2 * (Real.pi / 12) = Real.pi / 6 by ring]
  rw [Real.tan_pi_div_six] at h2
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_contra hle
  push Not at hle
  have hden : 0 < 1 - Real.tan (Real.pi / 12) ^ 2 := by nlinarith
  rw [div_eq_div_iff hs3p.ne' hden.ne'] at h2
  have hsq : (1 - Real.tan (Real.pi / 12) ^ 2) ^ 2 = 12 * Real.tan (Real.pi / 12) ^ 2 := by
    have := congrArg (· ^ 2) h2; nlinarith
  nlinarith

noncomputable def Da_R : ℝ := D_R a_R
noncomputable def Q_R : Plane := L_R a_R
noncomputable def G_R : Plane := L_R Da_R
noncomputable def Ma_R : Plane := M_R a_R
noncomputable def Na_R : Plane := N_R a_R
noncomputable def Nma_R : Plane := N_R (-a_R)
noncomputable def NbV_R : Plane := N_R bV_R
noncomputable def NmbV_R : Plane := N_R (-bV_R)
noncomputable def MDa_R : Plane := M_R Da_R
noncomputable def I0_R : Plane := meetR Na_R Q_R
noncomputable def V_R : Plane := meetR NbV_R G_R

noncomputable def p_R : Plane := halfAngleR (-2 * a_R)
noncomputable def q_R : Plane := v_R * p_R
noncomputable def f_R : Plane := ⟨-r3h, 1 / 2⟩
noncomputable def e0_R : Plane := ⟨-r3h, -(1 / 2)⟩
noncomputable def Eminus_R : Plane := ⟨-p_R.re, p_R.im⟩
noncomputable def Aminus_R : Plane := S_R q_R
noncomputable def Cminus_R : Plane := -S_R p_R
noncomputable def Z_R : Plane := ⟨1 / 2, -a_R⟩
noncomputable def Zb_R : Plane := Nma_R + v_R
noncomputable def R0_R : Plane := (1 / 2 / dot2 (-p_R) f_R) • f_R
noncomputable def s0_R : ℝ := Real.sqrt (1 - (1 / 2 - R0_R.re) ^ 2) - R0_R.im
noncomputable def Zs_R : Plane := ⟨1 / 2, -s0_R⟩
noncomputable def prj_R : ℝ := 1 / 2 - dot2 e0_R Z_R
noncomputable def Ue_R : Plane := Z_R + (prj_R • e0_R - Real.sqrt (1 - prj_R ^ 2) • Jvec e0_R)
noncomputable def Te_R : Plane := meetR Zs_R Zb_R
noncomputable def nLL_R : Plane := -Jvec (Te_R - Ue_R)
noncomputable def dLL_R : ℝ := dot2 nLL_R Ue_R
noncomputable def nUZ_R : Plane := Ue_R - Z_R
noncomputable def dUZ_R : ℝ := 1 + dot2 nUZ_R Z_R
noncomputable def nTZ_R : Plane := Te_R - Zb_R
noncomputable def dTZ_R : ℝ := 1 + dot2 nTZ_R Zb_R
noncomputable def nGM_R : Plane := G_R - Ma_R
noncomputable def nIN_R : Plane := I0_R - Na_R
noncomputable def dIN_R : ℝ := 1 + dot2 nIN_R Na_R
noncomputable def nVG_R : Plane := V_R - G_R
noncomputable def dVG_R : ℝ := 1 + dot2 nVG_R G_R
noncomputable def CLL_R : Plane := lineInterR nUZ_R dUZ_R nTZ_R dTZ_R
noncomputable def WA_R : Plane := lineInterR nIN_R dIN_R nVG_R dVG_R
noncomputable def l_R : Plane := R0_R - Zs_R

noncomputable def turn_R : Plane := halfAngleR t_R
noncomputable def n0_R : Plane := turn_R * u_R
noncomputable def n1_R : Plane := turn_R * v_R
noncomputable def n2_R : Plane := turn_R * w_R
noncomputable def H0_R : Plane := Q_R - MDa_R
noncomputable def den_R : ℝ := cross2 (-w_R) H0_R
noncomputable def lam_R : ℝ := cross2 (-n2_R) H0_R / den_R
noncomputable def mu_R : ℝ := cross2 (-w_R) (-n2_R) / den_R
noncomputable def pb_R : Plane := V_R - NbV_R
noncomputable def pc_R : Plane := V_R - G_R
noncomputable def gb_R : Plane := (1 / dot2 pb_R j_R) • pb_R
noncomputable def gc_R : Plane := (1 / dot2 pc_R k_R) • pc_R
noncomputable def gz_R : Plane := S_R n0_R + (turn_R.im • gb_R - (mu_R * H0_R.im) • gc_R)
noncomputable def m0_R : ℝ :=
  dot2 (S_R V_R) n0_R - dot2 NmbV_R n1_R - 1 / 2 -
    lam_R * (1 / 2) - mu_R * (1 + dot2 H0_R MDa_R)


lemma unitVec_add_mul (α β : ℝ) : unitVec α * unitVec β = unitVec (α + β) := by
  apply Complex.ext <;> simp [unitVec, Real.cos_add, Real.sin_add]; ring

lemma turn_R_eq : turn_R = unitVec δ_R := (unitVec_two_arctan t_R).symm
lemma n0_R_eq : n0_R = unitVec δ_R := by rw [n0_R, turn_R_eq, u_R_eq_unitVec, unitVec_add_mul, add_zero]
lemma n1_R_eq : n1_R = unitVec (δ_R + Real.pi / 3) := by rw [n1_R, turn_R_eq, v_R_eq_unitVec, unitVec_add_mul]
lemma n2_R_eq : n2_R = unitVec (δ_R + 2 * Real.pi / 3) := by rw [n2_R, turn_R_eq, w_R_eq_unitVec, unitVec_add_mul]

lemma p_R_eq : p_R = unitVec (-ψ_R) := by
  have h : -ψ_R = 2 * Real.arctan (-2 * a_R) := by
    unfold ψ_R; rw [show -2 * a_R = -(2 * a_R) by ring, Real.arctan_neg]; ring
  rw [h, p_R]; exact (unitVec_two_arctan _).symm

lemma p_R_eq_Cp : p_R = unitVec (-Real.pi / 6 + σ_R) := by rw [p_R_eq]; congr 1; unfold σ_R; ring
lemma neg_p_R_eq_Fp : -p_R = unitVec (5 * Real.pi / 6 + σ_R) := by
  rw [p_R_eq, show 5 * Real.pi / 6 + σ_R = -ψ_R + Real.pi by unfold σ_R; ring, unitVec_add_pi]
lemma q_R_eq_Bp : q_R = unitVec (Real.pi / 6 + σ_R) := by
  rw [q_R, v_R_eq_unitVec, p_R_eq, unitVec_add_mul]; congr 1; unfold σ_R; ring
lemma neg_q_R_eq_Ep : -q_R = unitVec (-5 * Real.pi / 6 + σ_R) := by
  rw [q_R_eq_Bp, ← unitVec_add_pi]
  have h : Real.pi / 6 + σ_R + Real.pi = -5 * Real.pi / 6 + σ_R + 2 * Real.pi := by ring
  apply Complex.ext <;> simp [unitVec, h]
lemma f_R_eq : f_R = unitVec (5 * Real.pi / 6) := by
  have h : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  apply Complex.ext <;> simp [f_R, r3h, unitVec, h, Real.cos_pi_div_six, Real.sin_pi_div_six]
lemma e0_R_eq : e0_R = unitVec (-5 * Real.pi / 6) := by
  have h : -5 * Real.pi / 6 = -(Real.pi - Real.pi / 6) := by ring
  rw [h]
  apply Complex.ext <;> simp only [e0_R, r3h, unitVec, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
lemma norm_f_R : ‖f_R‖ = 1 := f_R_eq ▸ norm_unitVec _
lemma norm_e0_R : ‖e0_R‖ = 1 := e0_R_eq ▸ norm_unitVec _
lemma norm_p_R : ‖p_R‖ = 1 := p_R_eq ▸ norm_unitVec _
lemma norm_q_R : ‖q_R‖ = 1 := q_R_eq_Bp ▸ norm_unitVec _

lemma Eminus_R_eq : Eminus_R = unitVec (-5 * Real.pi / 6 - σ_R) := by
  have h : -5 * Real.pi / 6 - σ_R = ψ_R - Real.pi := by unfold σ_R; ring
  have hpre : p_R.re = Real.cos ψ_R := by rw [p_R_eq]; simp [unitVec]
  have hpim : p_R.im = -Real.sin ψ_R := by rw [p_R_eq]; simp [unitVec]
  rw [h]
  apply Complex.ext <;> simp only [Eminus_R, unitVec, hpre, hpim, Real.cos_sub_pi, Real.sin_sub_pi]

lemma Aminus_R_eq : Aminus_R = unitVec (Real.pi / 2 - σ_R) := by
  rw [Aminus_R, q_R_eq_Bp, S_R_unitVec]; congr 1; unfold σ_R; ring

lemma Cminus_R_eq : Cminus_R = unitVec (-Real.pi / 6 - σ_R) := by
  rw [Cminus_R, p_R_eq, S_R_unitVec, ← unitVec_add_pi]
  have h : 2 * Real.pi / 3 - -ψ_R + Real.pi = -Real.pi / 6 - σ_R + 2 * Real.pi := by unfold σ_R; ring
  rw [h]
  apply Complex.ext <;> simp only [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma Fminus_eq_S_p : unitVec (5 * Real.pi / 6 - σ_R) = S_R p_R := by
  rw [p_R_eq, S_R_unitVec]; congr 1; unfold σ_R; ring

lemma Fminus_dot_sub_Fplus (z : Plane) :
    dot2 (unitVec (5 * Real.pi / 6 - σ_R)) z - dot2 (-p_R) z =
      -2 * dot2 (-p_R) (Jvec f_R) * dot2 (Jvec f_R) z := by
  have hc5 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hs5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hfp : -p_R = Real.cos σ_R • f_R + Real.sin σ_R • Jvec f_R := by
    rw [neg_p_R_eq_Fp]
    apply Complex.ext <;> simp only [unitVec, f_R, Jvec, r3h, Real.cos_add, Real.sin_add, hc5, hs5,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hfm : unitVec (5 * Real.pi / 6 - σ_R) = Real.cos σ_R • f_R - Real.sin σ_R • Jvec f_R := by
    apply Complex.ext <;> simp only [unitVec, f_R, Jvec, r3h, Real.cos_sub, Real.sin_sub, hc5, hs5,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs]
  rw [hfm, hfp]
  simp only [dot2, f_R, Jvec, r3h, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf; rw [hs, hs3]; ring

lemma dot2_p_Z : dot2 p_R Z_R = 1 / 2 := by
  simp only [dot2, p_R, halfAngleR, Z_R]
  have hd : 1 + (-2 * a_R) ^ 2 ≠ 0 := by positivity
  field_simp; ring

lemma dot2_q_Zb : dot2 q_R Zb_R = 1 / 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hZb : Zb_R = v_R * Z_R := by
    apply Complex.ext <;> simp [Zb_R, Nma_R, N_R, Z_R, v_R, j_R, Jvec, r3h] <;> ring
  rw [q_R, hZb]
  have : ∀ x y : Plane, dot2 (v_R * x) (v_R * y) = dot2 x y := fun x y => by
    simp only [dot2, v_R, r3h, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hs]; ring
  rw [this, dot2_p_Z]

lemma dot2_v_Zb : dot2 v_R Zb_R = 1 / 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [dot2, Zb_R, Nma_R, N_R, v_R, j_R, Jvec, r3h]; nlinarith

lemma Zb_eq_neg_Na : Zb_R = -Na_R := by
  apply Complex.ext <;> simp [Zb_R, Nma_R, Na_R, N_R, v_R, j_R, Jvec, r3h] <;> ring

lemma Ma_eq_neg_Z : Ma_R = -Z_R := by
  apply Complex.ext <;> simp [Ma_R, M_R, Z_R]

lemma dot2_neg_q_Na : dot2 (-q_R) Na_R = 1 / 2 := by
  rw [show Na_R = -Zb_R by rw [Zb_eq_neg_Na, neg_neg], dot2_neg_left, dot2_neg_right, neg_neg, dot2_q_Zb]

lemma dot2_neg_p_Ma : dot2 (-p_R) Ma_R = 1 / 2 := by
  rw [Ma_eq_neg_Z, dot2_neg_left, dot2_neg_right, neg_neg, dot2_p_Z]

lemma dot2_neg_p_R0 (h : dot2 (-p_R) f_R ≠ 0) : dot2 (-p_R) R0_R = 1 / 2 := by
  rw [R0_R, dot2_smul_right]; field_simp

lemma dot2_u_Ma : dot2 u_R Ma_R = -(1 / 2) := by simp [dot2, u_R, Ma_R, M_R]

lemma dot2_nLL_Te : dot2 nLL_R Te_R = dLL_R := by
  simp [nLL_R, dLL_R, dot2, Jvec]; ring

lemma dot2_n1_j : dot2 n1_R j_R = turn_R.im := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [dot2, n1_R, v_R, j_R, Jvec, r3h, Complex.mul_re, Complex.mul_im]; ring_nf; rw [hs]; ring

lemma neg_n2_eq (h : den_R ≠ 0) : -n2_R = lam_R • (-w_R) + mu_R • H0_R := by
  unfold den_R at h; unfold lam_R mu_R den_R
  simp only [cross2, Complex.neg_re, Complex.neg_im] at h
  have hd : -w_R.re * H0_R.im - -w_R.im * H0_R.re ≠ 0 := h
  apply Complex.ext
  · simp only [Complex.neg_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, cross2, Complex.neg_im]
    rw [zero_mul, sub_zero, zero_mul, sub_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring
  · simp only [Complex.neg_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, cross2, Complex.neg_re]
    rw [zero_mul, add_zero, zero_mul, add_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring

lemma norm_H0_R (h : 0 ≤ 1 - (Q_R.re + 1 / 2) ^ 2) : ‖H0_R‖ = 1 := by
  have hsq : ‖H0_R‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : H0_R.re = Q_R.re + 1 / 2 := by simp [H0_R, MDa_R, M_R]
    have him : H0_R.im = -Real.sqrt (1 - (Q_R.re + 1 / 2) ^ 2) := by
      simp [H0_R, MDa_R, M_R, Da_R, D_R, Q_R]
    rw [hre, him, neg_mul_neg, Real.mul_self_sqrt h]; ring
  nlinarith [norm_nonneg H0_R]

lemma norm_G_sub_Ma (h : 0 ≤ 1 - (Q_R.re + 1 / 2) ^ 2) : ‖G_R - Ma_R‖ = 1 := by
  have heq : G_R - Ma_R = S_R (-H0_R) := by
    rw [S_R_neg, H0_R, show S_R (Q_R - MDa_R) = S_R Q_R - S_R MDa_R by
      rw [sub_eq_add_neg, S_R_add, S_R_neg, ← sub_eq_add_neg]]
    rw [Q_R, S_R_L, MDa_R, S_R_M]; simp [G_R, Ma_R]
  rw [heq, S_R, show ‖reflIso (Real.pi / 3) (-H0_R)‖ = ‖-H0_R‖ by
    have := (reflIso (Real.pi / 3)).dist_eq (-H0_R) 0
    simpa [Complex.dist_eq] using this]
  rw [norm_neg]; exact norm_H0_R h

lemma norm_Ue_sub_Z (h : 0 ≤ 1 - prj_R ^ 2) : ‖Ue_R - Z_R‖ = 1 := by
  have hre : (Ue_R - Z_R) = prj_R • e0_R - Real.sqrt (1 - prj_R ^ 2) • Jvec e0_R := by
    simp [Ue_R]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖Ue_R - Z_R‖ ^ 2 = 1 := by
    rw [hre, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, e0_R, Jvec, r3h]
    nlinarith [Real.sq_sqrt h]
  nlinarith [norm_nonneg (Ue_R - Z_R)]

lemma dot2_e0_Ue : dot2 e0_R Ue_R = 1 / 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs]
  simp only [dot2, Ue_R, prj_R, e0_R, Jvec, r3h, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring_nf; rw [hs, hs3]; ring

lemma norm_l_R (h : 0 ≤ 1 - (1 / 2 - R0_R.re) ^ 2) : ‖l_R‖ = 1 := by
  have hsq : ‖l_R‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : l_R.re = R0_R.re - 1 / 2 := by simp [l_R, Zs_R]
    have him : l_R.im = Real.sqrt (1 - (1 / 2 - R0_R.re) ^ 2) := by simp [l_R, Zs_R, s0_R]
    rw [hre, him, Real.mul_self_sqrt h]; ring
  nlinarith [norm_nonneg l_R]


@[inline] def v2Neg (a : Vec2Iv) : Vec2Iv := (ivNeg a.1, ivNeg a.2)
@[inline] def v2J (a : Vec2Iv) : Vec2Iv := (ivNeg a.2, a.1)
@[inline] def v2MulC (a b : Vec2Iv) : Vec2Iv :=
  (ivSub (ivMul a.1 b.1) (ivMul a.2 b.2), ivAdd (ivMul a.1 b.2) (ivMul a.2 b.1))
@[inline] def v2Exact (p : ExactPlane) : Vec2Iv := ((p.1, p.1), (p.2.1, p.2.1))
@[inline] def TWO_IV : Iv := (2 * ONE, 2 * ONE)
@[inline] def MTWO_IV : Iv := (-2 * ONE, -2 * ONE)

lemma inVec2_neg {p : Plane} {a : Vec2Iv} (h : inVec2 p a) : inVec2 (-p) (v2Neg a) :=
  ⟨inIv_neg h.1, inIv_neg h.2⟩
lemma inVec2_J {p : Plane} {a : Vec2Iv} (h : inVec2 p a) : inVec2 (Jvec p) (v2J a) :=
  ⟨inIv_neg h.2, h.1⟩
lemma inVec2_mulC {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inVec2 (p * q) (v2MulC a b) :=
  ⟨by rw [Complex.mul_re]; exact inIv_sub (inIv_mul hp.1 hq.1) (inIv_mul hp.2 hq.2),
   by rw [Complex.mul_im]; exact inIv_add (inIv_mul hp.1 hq.2) (inIv_mul hp.2 hq.1)⟩
lemma inIv_two : inIv 2 TWO_IV := by unfold inIv TWO_IV ONE; norm_num
lemma inIv_mtwo : inIv (-2) MTWO_IV := by unfold inIv MTWO_IV ONE; norm_num
lemma inIv_neghalf : inIv (-(1 / 2)) (ivNeg HALF_IV) := inIv_neg inIv_half

lemma pos_of_inIv {x : ℝ} {a : Iv} (h : inIv x a) (hp : 0 < a.1) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast hp) one_pos_R) h.1
lemma nonneg_of_inIv {x : ℝ} {a : Iv} (h : inIv x a) (hp : 0 ≤ a.1) : 0 ≤ x :=
  le_trans (div_nonneg (by exact_mod_cast hp) one_pos_R.le) h.1
lemma neg_of_inIv {x : ℝ} {a : Iv} (h : inIv x a) (hn : a.2 < 0) : x < 0 :=
  lt_of_le_of_lt h.2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) one_pos_R)
lemma le_planeOff_of_inIv {x : ℝ} {a : Iv} {p : ExactPlane} (h : inIv x a) (hle : a.2 ≤ p.2.2) :
    x ≤ (p.2.2 : ℝ) / (ONE : ℝ) := by
  exact le_trans h.2 ((div_le_div_iff_of_pos_right one_pos_R).mpr (by exact_mod_cast hle))

def aIv : Iv := ivRat 251 2000
def bVIv : Iv := ivRat (-37033) 1000000
def tIv : Iv := ivRat 13 250
def uIv : Vec2Iv := (ONE_IV, ZERO_IV)
def vIv : Vec2Iv := (HALF_IV, S3H_IV)
def wIv : Vec2Iv := (ivNeg HALF_IV, S3H_IV)
def jIv : Vec2Iv := v2J vIv
def kIv : Vec2Iv := v2Neg (v2J wIv)
def MIv (d : Iv) : Vec2Iv := (ivNeg HALF_IV, d)
def NIv (b : Iv) : Vec2Iv := v2Add (v2Scale (ivNeg HALF_IV) vIv) (v2Scale b jIv)
def LIv (c : Iv) : Vec2Iv := v2Add (v2Scale (ivNeg HALF_IV) wIv) (v2Scale c kIv)
def DIv (c : Iv) : Iv :=
  let l := LIv c
  ivAdd l.2 (ivSqrt (ivSub ONE_IV (ivSq (ivAdd l.1 HALF_IV))))
def meetIv (m l : Vec2Iv) : Vec2Iv :=
  let h := v2Sub l m
  let hh := v2Dot h h
  let s := ivSqrt (ivSub (ivDiv ONE_IV hh) (ivMul HALF_IV HALF_IV))
  v2Add (v2Scale HALF_IV (v2Add m l)) (v2Scale s (v2J h))
def haIv (m : Iv) : Vec2Iv :=
  let d := ivAdd ONE_IV (ivSq m)
  (ivDiv (ivSub ONE_IV (ivSq m)) d, ivDiv (ivMul TWO_IV m) d)
def lineInterV (n1 : Vec2Iv) (d1 : Iv) (n2 : Vec2Iv) (d2 : Iv) : Vec2Iv :=
  (lineInterIv n1 d1 n2 d2).1

def DaIv : Iv := DIv aIv
def QIv : Vec2Iv := LIv aIv
def GIv : Vec2Iv := LIv DaIv
def MaIv : Vec2Iv := MIv aIv
def NaIv : Vec2Iv := NIv aIv
def NmaIv : Vec2Iv := NIv (ivNeg aIv)
def NbVIv : Vec2Iv := NIv bVIv
def NmbVIv : Vec2Iv := NIv (ivNeg bVIv)
def MDaIv : Vec2Iv := MIv DaIv
def I0Iv : Vec2Iv := meetIv NaIv QIv
def VIv : Vec2Iv := meetIv NbVIv GIv
def pIv : Vec2Iv := haIv (ivMul MTWO_IV aIv)
def qIv : Vec2Iv := v2MulC vIv pIv
def fIv : Vec2Iv := (ivNeg S3H_IV, HALF_IV)
def e0Iv : Vec2Iv := (ivNeg S3H_IV, ivNeg HALF_IV)
def EminusIv : Vec2Iv := (ivNeg pIv.1, pIv.2)
def AminusIv : Vec2Iv := v2Refl60 qIv
def ZIv : Vec2Iv := (HALF_IV, ivNeg aIv)
def ZbIv : Vec2Iv := v2Add NmaIv vIv
def R0Iv : Vec2Iv := v2Scale (ivDiv HALF_IV (v2Dot (v2Neg pIv) fIv)) fIv
def s0Iv : Iv := ivSub (ivSqrt (ivSub ONE_IV (ivSq (ivSub HALF_IV R0Iv.1)))) R0Iv.2
def ZsIv : Vec2Iv := (HALF_IV, ivNeg s0Iv)
def prjIv : Iv := ivSub HALF_IV (v2Dot e0Iv ZIv)
def UeIv : Vec2Iv := v2Add ZIv (v2Sub (v2Scale prjIv e0Iv) (v2Scale (ivSqrt (ivSub ONE_IV (ivSq prjIv))) (v2J e0Iv)))
def TeIv : Vec2Iv := meetIv ZsIv ZbIv
def nLLIv : Vec2Iv := v2Neg (v2J (v2Sub TeIv UeIv))
def dLLIv : Iv := v2Dot nLLIv UeIv
def nUZIv : Vec2Iv := v2Sub UeIv ZIv
def dUZIv : Iv := ivAdd ONE_IV (v2Dot nUZIv ZIv)
def nTZIv : Vec2Iv := v2Sub TeIv ZbIv
def dTZIv : Iv := ivAdd ONE_IV (v2Dot nTZIv ZbIv)
def nGMIv : Vec2Iv := v2Sub GIv MaIv
def nINIv : Vec2Iv := v2Sub I0Iv NaIv
def dINIv : Iv := ivAdd ONE_IV (v2Dot nINIv NaIv)
def nVGIv : Vec2Iv := v2Sub VIv GIv
def dVGIv : Iv := ivAdd ONE_IV (v2Dot nVGIv GIv)
def CLLIv : Vec2Iv := lineInterV nUZIv dUZIv nTZIv dTZIv
def WAIv : Vec2Iv := lineInterV nINIv dINIv nVGIv dVGIv
def lIv : Vec2Iv := v2Sub R0Iv ZsIv
def turnIv : Vec2Iv := haIv tIv
def n0Iv : Vec2Iv := v2MulC turnIv uIv
def n1Iv : Vec2Iv := v2MulC turnIv vIv
def n2Iv : Vec2Iv := v2MulC turnIv wIv
def H0Iv : Vec2Iv := v2Sub QIv MDaIv
def denIv : Iv := v2Cross (v2Neg wIv) H0Iv
def lamIv : Iv := ivDiv (v2Cross (v2Neg n2Iv) H0Iv) denIv
def muIv : Iv := ivDiv (v2Cross (v2Neg wIv) (v2Neg n2Iv)) denIv
def pbIv : Vec2Iv := v2Sub VIv NbVIv
def pcIv : Vec2Iv := v2Sub VIv GIv
def gbIv : Vec2Iv := v2Scale (ivDiv ONE_IV (v2Dot pbIv jIv)) pbIv
def gcIv : Vec2Iv := v2Scale (ivDiv ONE_IV (v2Dot pcIv kIv)) pcIv
def gzIv : Vec2Iv := v2Add (v2Refl60 n0Iv) (v2Sub (v2Scale turnIv.2 gbIv) (v2Scale (ivMul muIv H0Iv.2) gcIv))
def m0Iv : Iv :=
  ivSub (ivSub (ivSub (ivSub (v2Dot (v2Refl60 VIv) n0Iv) (v2Dot NmbVIv n1Iv)) HALF_IV)
    (ivMul lamIv HALF_IV)) (ivMul muIv (ivAdd ONE_IV (v2Dot H0Iv MDaIv)))

lemma inIv_quarter : inIv (1 / 4 : ℝ) (ivMul HALF_IV HALF_IV) := by
  rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num]; exact inIv_mul inIv_half inIv_half

lemma inVec2_meet {m l : Plane} {im il : Vec2Iv} (hm : inVec2 m im) (hl : inVec2 l il)
    (h1 : (v2Dot (v2Sub il im) (v2Sub il im)).1 > 0)
    (h2 : (ivSub (ivDiv ONE_IV (v2Dot (v2Sub il im) (v2Sub il im))) (ivMul HALF_IV HALF_IV)).1 ≥ 0) :
    inVec2 (meetR m l) (meetIv im il) :=
  inVec2_add (inVec2_scale inIv_half (inVec2_add hm hl))
    (inVec2_scale (inIv_sqrt (inIv_sub (inIv_div inIv_one (inIv_v2Dot (inVec2_sub hl hm) (inVec2_sub hl hm)) (Or.inl h1))
      inIv_quarter) h2) (inVec2_J (inVec2_sub hl hm)))

lemma inVec2_ha {m : ℝ} {im : Iv} (hm : inIv m im) (hd : (ivAdd ONE_IV (ivSq im)).1 > 0) :
    inVec2 (halfAngleR m) (haIv im) :=
  ⟨inIv_div (inIv_sub inIv_one (inIv_sq hm)) (inIv_add inIv_one (inIv_sq hm)) (Or.inl hd),
   inIv_div (inIv_mul inIv_two hm) (inIv_add inIv_one (inIv_sq hm)) (Or.inl hd)⟩

def g_rad_Da : Bool := (ivSub ONE_IV (ivSq (ivAdd QIv.1 HALF_IV))).1 ≥ 0
def g_I0_hh : Bool := (v2Dot (v2Sub QIv NaIv) (v2Sub QIv NaIv)).1 > 0
def g_I0_rad : Bool := (ivSub (ivDiv ONE_IV (v2Dot (v2Sub QIv NaIv) (v2Sub QIv NaIv))) (ivMul HALF_IV HALF_IV)).1 ≥ 0
def g_V_hh : Bool := (v2Dot (v2Sub GIv NbVIv) (v2Sub GIv NbVIv)).1 > 0
def g_V_rad : Bool := (ivSub (ivDiv ONE_IV (v2Dot (v2Sub GIv NbVIv) (v2Sub GIv NbVIv))) (ivMul HALF_IV HALF_IV)).1 ≥ 0
def g_p_d : Bool := (ivAdd ONE_IV (ivSq (ivMul MTWO_IV aIv))).1 > 0
def g_t_d : Bool := (ivAdd ONE_IV (ivSq tIv)).1 > 0
def g_pf : Bool := (v2Dot (v2Neg pIv) fIv).1 > 0
def g_s0_rad : Bool := (ivSub ONE_IV (ivSq (ivSub HALF_IV R0Iv.1))).1 ≥ 0
def g_prj_rad : Bool := (ivSub ONE_IV (ivSq prjIv)).1 ≥ 0
def g_Te_hh : Bool := (v2Dot (v2Sub ZbIv ZsIv) (v2Sub ZbIv ZsIv)).1 > 0
def g_Te_rad : Bool := (ivSub (ivDiv ONE_IV (v2Dot (v2Sub ZbIv ZsIv) (v2Sub ZbIv ZsIv))) (ivMul HALF_IV HALF_IV)).1 ≥ 0
def g_CLL_ok : Bool := (lineInterIv nUZIv dUZIv nTZIv dTZIv).2
def g_WA_ok : Bool := (lineInterIv nINIv dINIv nVGIv dVGIv).2
def g_den : Bool := denIv.1 > 0
def g_pbj : Bool := (v2Dot pbIv jIv).1 > 0
def g_pck : Bool := (v2Dot pcIv kIv).1 > 0

theorem zg_guards_geom :
    g_rad_Da && g_I0_hh && g_I0_rad && g_V_hh && g_V_rad && g_p_d && g_t_d && g_pf &&
    g_s0_rad && g_prj_rad && g_Te_hh && g_Te_rad && g_CLL_ok && g_WA_ok && g_den && g_pbj && g_pck = true := by
  decide +kernel

private lemma and_left_of {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
private lemma and_right_of {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

lemma a_in : inIv a_R aIv := by simpa [a_R, aIv] using inIv_rat 251 (by decide : 0 < 2000)
lemma bV_in : inIv bV_R bVIv := by simpa [bV_R, bVIv] using inIv_rat (-37033) (by decide : 0 < 1000000)
lemma t_in : inIv t_R tIv := by simpa [t_R, tIv] using inIv_rat 13 (by decide : 0 < 250)
lemma u_in : inVec2 u_R uIv := ⟨inIv_one, inIv_zero⟩
lemma v_in : inVec2 v_R vIv := ⟨inIv_half, sqrt3_half_in_S3H_IV⟩
lemma w_in : inVec2 w_R wIv := ⟨inIv_neghalf, sqrt3_half_in_S3H_IV⟩
lemma j_in : inVec2 j_R jIv := inVec2_J v_in
lemma k_in : inVec2 k_R kIv := inVec2_neg (inVec2_J w_in)
lemma M_in {d : ℝ} {id : Iv} (h : inIv d id) : inVec2 (M_R d) (MIv id) := ⟨inIv_neghalf, h⟩
lemma N_in {b : ℝ} {ib : Iv} (h : inIv b ib) : inVec2 (N_R b) (NIv ib) :=
  inVec2_add (inVec2_scale inIv_neghalf v_in) (inVec2_scale h j_in)
lemma L_in {c : ℝ} {ic : Iv} (h : inIv c ic) : inVec2 (L_R c) (LIv ic) :=
  inVec2_add (inVec2_scale inIv_neghalf w_in) (inVec2_scale h k_in)
lemma Q_in : inVec2 Q_R QIv := L_in a_in
lemma Ma_in : inVec2 Ma_R MaIv := M_in a_in
lemma Na_in : inVec2 Na_R NaIv := N_in a_in
lemma Nma_in : inVec2 Nma_R NmaIv := N_in (inIv_neg a_in)
lemma NbV_in : inVec2 NbV_R NbVIv := N_in bV_in
lemma NmbV_in : inVec2 NmbV_R NmbVIv := N_in (inIv_neg bV_in)
lemma f_in : inVec2 f_R fIv := ⟨inIv_neg sqrt3_half_in_S3H_IV, inIv_half⟩
lemma e0_in : inVec2 e0_R e0Iv := ⟨inIv_neg sqrt3_half_in_S3H_IV, inIv_neghalf⟩
lemma Z_in : inVec2 Z_R ZIv := ⟨inIv_half, inIv_neg a_in⟩
lemma Zb_in : inVec2 Zb_R ZbIv := inVec2_add Nma_in v_in

lemma g_rad_Da_ok : (ivSub ONE_IV (ivSq (ivAdd QIv.1 HALF_IV))).1 ≥ 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true, g_rad_Da, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
lemma Da_in : inIv Da_R DaIv :=
  inIv_add Q_in.2 (inIv_sqrt (inIv_sub inIv_one (inIv_sq (inIv_add Q_in.1 inIv_half))) g_rad_Da_ok)
lemma G_in : inVec2 G_R GIv := L_in Da_in
lemma MDa_in : inVec2 MDa_R MDaIv := M_in Da_in

lemma I0_in : inVec2 I0_R I0Iv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact inVec2_meet Na_in Q_in (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)

lemma V_in : inVec2 V_R VIv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact inVec2_meet NbV_in G_in (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2)

lemma p_in : inVec2 p_R pIv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact inVec2_ha (inIv_mul inIv_mtwo a_in) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.2)

lemma turn_in : inVec2 turn_R turnIv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact inVec2_ha t_in (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.2)

lemma q_in : inVec2 q_R qIv := inVec2_mulC v_in p_in
lemma Eminus_in : inVec2 Eminus_R EminusIv := ⟨inIv_neg p_in.1, p_in.2⟩
lemma Aminus_in : inVec2 Aminus_R AminusIv := inVec2_refl60 q_in

lemma pf_iv_pos : (v2Dot (v2Neg pIv) fIv).1 > 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1.1.1.1.2

lemma pf_pos : 0 < dot2 (-p_R) f_R := pos_of_inIv (inIv_v2Dot (inVec2_neg p_in) f_in) pf_iv_pos
lemma R0_in : inVec2 R0_R R0Iv :=
  inVec2_scale (inIv_div inIv_half (inIv_v2Dot (inVec2_neg p_in) f_in) (Or.inl pf_iv_pos)) f_in

lemma s0_rad_iv_nn : (ivSub ONE_IV (ivSq (ivSub HALF_IV R0Iv.1))).1 ≥ 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1.1.1.2

lemma s0_in : inIv s0_R s0Iv :=
  inIv_sub (inIv_sqrt (inIv_sub inIv_one (inIv_sq (inIv_sub inIv_half R0_in.1))) s0_rad_iv_nn) R0_in.2
lemma Zs_in : inVec2 Zs_R ZsIv := ⟨inIv_half, inIv_neg s0_in⟩
lemma prj_in : inIv prj_R prjIv := inIv_sub inIv_half (inIv_v2Dot e0_in Z_in)

lemma prj_rad_iv_nn : (ivSub ONE_IV (ivSq prjIv)).1 ≥ 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1.1.1.1.1.2

lemma Ue_in : inVec2 Ue_R UeIv :=
  inVec2_add Z_in (inVec2_sub (inVec2_scale prj_in e0_in)
    (inVec2_scale (inIv_sqrt (inIv_sub inIv_one (inIv_sq prj_in)) prj_rad_iv_nn) (inVec2_J e0_in)))

lemma Te_in : inVec2 Te_R TeIv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact inVec2_meet Zs_in Zb_in (of_decide_eq_true h.1.1.1.1.1.1.2) (of_decide_eq_true h.1.1.1.1.1.2)

lemma nLL_in : inVec2 nLL_R nLLIv := inVec2_neg (inVec2_J (inVec2_sub Te_in Ue_in))
lemma dLL_in : inIv dLL_R dLLIv := inIv_v2Dot nLL_in Ue_in
lemma nUZ_in : inVec2 nUZ_R nUZIv := inVec2_sub Ue_in Z_in
lemma dUZ_in : inIv dUZ_R dUZIv := inIv_add inIv_one (inIv_v2Dot nUZ_in Z_in)
lemma nTZ_in : inVec2 nTZ_R nTZIv := inVec2_sub Te_in Zb_in
lemma dTZ_in : inIv dTZ_R dTZIv := inIv_add inIv_one (inIv_v2Dot nTZ_in Zb_in)
lemma nGM_in : inVec2 nGM_R nGMIv := inVec2_sub G_in Ma_in
lemma nIN_in : inVec2 nIN_R nINIv := inVec2_sub I0_in Na_in
lemma dIN_in : inIv dIN_R dINIv := inIv_add inIv_one (inIv_v2Dot nIN_in Na_in)
lemma nVG_in : inVec2 nVG_R nVGIv := inVec2_sub V_in G_in
lemma dVG_in : inIv dVG_R dVGIv := inIv_add inIv_one (inIv_v2Dot nVG_in G_in)
lemma l_in : inVec2 l_R lIv := inVec2_sub R0_in Zs_in

lemma n0_in : inVec2 n0_R n0Iv := inVec2_mulC turn_in u_in
lemma n1_in : inVec2 n1_R n1Iv := inVec2_mulC turn_in v_in
lemma n2_in : inVec2 n2_R n2Iv := inVec2_mulC turn_in w_in
lemma H0_in : inVec2 H0_R H0Iv := inVec2_sub Q_in MDa_in
lemma den_in : inIv den_R denIv := inIv_v2Cross (inVec2_neg w_in) H0_in

lemma den_iv_pos : denIv.1 > 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.2
lemma pbj_iv_pos : (v2Dot pbIv jIv).1 > 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2
lemma pck_iv_pos : (v2Dot pcIv kIv).1 > 0 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

lemma den_pos : 0 < den_R := pos_of_inIv den_in den_iv_pos
lemma pb_in : inVec2 pb_R pbIv := inVec2_sub V_in NbV_in
lemma pc_in : inVec2 pc_R pcIv := inVec2_sub V_in G_in
lemma pbj_pos : 0 < dot2 pb_R j_R := pos_of_inIv (inIv_v2Dot pb_in j_in) pbj_iv_pos
lemma pck_pos : 0 < dot2 pc_R k_R := pos_of_inIv (inIv_v2Dot pc_in k_in) pck_iv_pos
lemma lam_in : inIv lam_R lamIv := inIv_div (inIv_v2Cross (inVec2_neg n2_in) H0_in) den_in (Or.inl den_iv_pos)
lemma mu_in : inIv mu_R muIv := inIv_div (inIv_v2Cross (inVec2_neg w_in) (inVec2_neg n2_in)) den_in (Or.inl den_iv_pos)
lemma gb_in : inVec2 gb_R gbIv := inVec2_scale (inIv_div inIv_one (inIv_v2Dot pb_in j_in) (Or.inl pbj_iv_pos)) pb_in
lemma gc_in : inVec2 gc_R gcIv := inVec2_scale (inIv_div inIv_one (inIv_v2Dot pc_in k_in) (Or.inl pck_iv_pos)) pc_in
lemma gz_in : inVec2 gz_R gzIv :=
  inVec2_add (inVec2_refl60 n0_in) (inVec2_sub (inVec2_scale turn_in.2 gb_in)
    (inVec2_scale (inIv_mul mu_in H0_in.2) gc_in))
lemma m0_in : inIv m0_R m0Iv :=
  inIv_sub (inIv_sub (inIv_sub (inIv_sub (inIv_v2Dot (inVec2_refl60 V_in) n0_in)
    (inIv_v2Dot NmbV_in n1_in)) inIv_half) (inIv_mul lam_in inIv_half))
    (inIv_mul mu_in (inIv_add inIv_one (inIv_v2Dot H0_in MDa_in)))

lemma norm_H0 : ‖H0_R‖ = 1 :=
  norm_H0_R (nonneg_of_inIv (inIv_sub inIv_one (inIv_sq (inIv_add Q_in.1 inIv_half))) g_rad_Da_ok)
lemma norm_nGM : ‖nGM_R‖ = 1 :=
  norm_G_sub_Ma (nonneg_of_inIv (inIv_sub inIv_one (inIv_sq (inIv_add Q_in.1 inIv_half))) g_rad_Da_ok)
lemma norm_nUZ : ‖nUZ_R‖ = 1 :=
  norm_Ue_sub_Z (nonneg_of_inIv (inIv_sub inIv_one (inIv_sq prj_in)) prj_rad_iv_nn)
lemma norm_l : ‖l_R‖ = 1 :=
  norm_l_R (nonneg_of_inIv (inIv_sub inIv_one (inIv_sq (inIv_sub inIv_half R0_in.1))) s0_rad_iv_nn)

lemma norm_nIN : ‖nIN_R‖ = 1 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact norm_meetR_left (pos_of_inIv (inIv_v2Dot (inVec2_sub Q_in Na_in) (inVec2_sub Q_in Na_in)) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
    (nonneg_of_inIv (inIv_sub (inIv_div inIv_one (inIv_v2Dot (inVec2_sub Q_in Na_in) (inVec2_sub Q_in Na_in)) (Or.inl (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))) inIv_quarter) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))

lemma norm_pb : ‖pb_R‖ = 1 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact norm_meetR_left (pos_of_inIv (inIv_v2Dot (inVec2_sub G_in NbV_in) (inVec2_sub G_in NbV_in)) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
    (nonneg_of_inIv (inIv_sub (inIv_div inIv_one (inIv_v2Dot (inVec2_sub G_in NbV_in) (inVec2_sub G_in NbV_in)) (Or.inl (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2))) inIv_quarter) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2))

lemma norm_pc : ‖pc_R‖ = 1 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact norm_meetR_right (pos_of_inIv (inIv_v2Dot (inVec2_sub G_in NbV_in) (inVec2_sub G_in NbV_in)) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
    (nonneg_of_inIv (inIv_sub (inIv_div inIv_one (inIv_v2Dot (inVec2_sub G_in NbV_in) (inVec2_sub G_in NbV_in)) (Or.inl (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.1.2))) inIv_quarter) (of_decide_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2))

lemma norm_Te_sub_Zs : ‖Te_R - Zs_R‖ = 1 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact norm_meetR_left (pos_of_inIv (inIv_v2Dot (inVec2_sub Zb_in Zs_in) (inVec2_sub Zb_in Zs_in)) (of_decide_eq_true h.1.1.1.1.1.1.2))
    (nonneg_of_inIv (inIv_sub (inIv_div inIv_one (inIv_v2Dot (inVec2_sub Zb_in Zs_in) (inVec2_sub Zb_in Zs_in)) (Or.inl (of_decide_eq_true h.1.1.1.1.1.1.2))) inIv_quarter) (of_decide_eq_true h.1.1.1.1.1.2))

lemma norm_nTZ : ‖nTZ_R‖ = 1 := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact norm_meetR_right (pos_of_inIv (inIv_v2Dot (inVec2_sub Zb_in Zs_in) (inVec2_sub Zb_in Zs_in)) (of_decide_eq_true h.1.1.1.1.1.1.2))
    (nonneg_of_inIv (inIv_sub (inIv_div inIv_one (inIv_v2Dot (inVec2_sub Zb_in Zs_in) (inVec2_sub Zb_in Zs_in)) (Or.inl (of_decide_eq_true h.1.1.1.1.1.1.2))) inIv_quarter) (of_decide_eq_true h.1.1.1.1.1.2))

def zgDualOk : Bool :=
  decide (lamIv.1 > 0) && decide (muIv.1 > 0) && decide (H0Iv.2.2 < 0) &&
  decide (turnIv.2.1 > 0) && decide (m0Iv.1 > 0) &&
  decide ((ivAdd m0Iv (v2Dot gzIv (v2Sub I0Iv VIv))).1 > 0) &&
  decide ((ivAdd m0Iv (v2Dot gzIv (v2Sub WAIv VIv))).1 > 0)

def zgSpragueOk : Bool :=
  decide (pIv.2.2 < 0) && decide ((v2Dot (v2Neg qIv) jIv).1 > 0) &&
  decide ((v2Dot vIv (v2J qIv)).1 > 0) && decide ((v2Dot uIv (v2J pIv)).1 > 0) &&
  decide (nUZIv.2.2 < 0) && decide ((v2Dot nTZIv (v2J qIv)).1 > 0) &&
  decide ((v2Dot nGMIv (v2J pIv)).2 < 0) && decide ((v2Dot nGMIv kIv).1 > 0) &&
  decide ((v2Dot nINIv jIv).1 > 0) && decide ((v2Dot nVGIv kIv).1 > 0)

def zgConesOk : Bool :=
  decide ((v2Cross (v2Neg uIv) nUZIv).1 > 0) && decide ((v2Cross nTZIv (v2Neg qIv)).1 > 0) &&
  decide ((v2Cross nGMIv pIv).1 > 0) && decide ((v2Cross vIv nINIv).1 > 0) &&
  decide ((v2Cross nVGIv wIv).1 > 0) && decide ((v2Cross nUZIv nTZIv).1 > 0) &&
  decide ((v2Cross nUZIv nLLIv).1 > 0) && decide ((v2Cross nLLIv nTZIv).1 > 0) &&
  decide ((v2Cross nINIv nVGIv).1 > 0)

def zgLlOk : Bool :=
  decide ((ivSub dUZIv (v2Dot nUZIv TeIv)).1 > 0) && decide ((ivSub dTZIv (v2Dot nTZIv UeIv)).1 > 0) &&
  decide ((ivSub (v2Dot e0Iv TeIv) HALF_IV).1 > 0) && decide ((ivSub (v2Dot e0Iv CLLIv) HALF_IV).1 > 0) &&
  decide ((ivSub (v2Dot EminusIv UeIv) HALF_IV).1 > 0) && decide ((ivSub (v2Dot EminusIv TeIv) HALF_IV).1 > 0) &&
  decide ((ivSub (v2Dot EminusIv CLLIv) HALF_IV).1 > 0) &&
  decide ((ivSub (ivNeg s0Iv) UeIv.2).1 > 0) && decide ((ivSub (ivNeg s0Iv) TeIv.2).1 > 0) &&
  decide ((ivSub (ivNeg s0Iv) CLLIv.2).1 > 0) &&
  decide ((v2Dot (v2Sub TeIv ZsIv) (v2Sub UeIv TeIv)).1 > 0) &&
  decide ((v2Dot (v2Sub TeIv ZsIv) (v2Sub CLLIv TeIv)).1 > 0)

def zgLlChordOk : Bool :=
  decide ((v2Dot (v2Neg pIv) (v2J fIv)).1 > 0) &&
  decide (lIv.2.1 > 0) && decide ((v2Dot lIv fIv).1 > 0) &&
  decide ((ivSub (ivMul (v2Dot lIv (v2J fIv)) (v2Dot (v2Neg pIv) fIv))
    (ivMul (v2Dot lIv fIv) (v2Dot (v2Neg pIv) (v2J fIv)))).1 > 0)

def zgTopOk : Bool :=
  decide ((ivSub dINIv (v2Dot nINIv VIv)).1 > 0) && decide ((ivSub dVGIv (v2Dot nVGIv I0Iv)).1 > 0) &&
  decide ((ivSub (v2Dot AminusIv I0Iv) HALF_IV).1 > 0) &&
  decide ((ivSub (v2Dot AminusIv VIv) HALF_IV).1 > 0) &&
  decide ((ivSub (v2Dot AminusIv WAIv) HALF_IV).1 > 0) &&
  decide ((v2Dot (v2Sub I0Iv QIv) kIv).1 > 0) &&
  decide ((v2Dot (v2Sub VIv QIv) kIv).1 > 0) &&
  decide ((v2Dot (v2Sub WAIv QIv) kIv).1 > 0)

theorem zg_dual_ok : zgDualOk = true := by decide +kernel
theorem zg_sprague_ok : zgSpragueOk = true := by decide +kernel
theorem zg_cones_ok : zgConesOk = true := by decide +kernel
theorem zg_ll_ok : zgLlOk = true := by decide +kernel
theorem zg_ll_chord_ok : zgLlChordOk = true := by decide +kernel
theorem zg_top_ok : zgTopOk = true := by decide +kernel

lemma cross_nUZ_nTZ_pos : 0 < cross2 nUZ_R nTZ_R := by
  have h := zg_cones_ok; unfold zgConesOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact pos_of_inIv (inIv_v2Cross nUZ_in nTZ_in) h.1.1.1.2

lemma cross_nIN_nVG_pos : 0 < cross2 nIN_R nVG_R := by
  have h := zg_cones_ok; unfold zgConesOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact pos_of_inIv (inIv_v2Cross nIN_in nVG_in) h.2

lemma CLL_in : inVec2 CLL_R CLLIv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact lineInterIv_sound nUZ_in dUZ_in nTZ_in dTZ_in
    (lineInterR_dot_left cross_nUZ_nTZ_pos.ne') (lineInterR_dot_right cross_nUZ_nTZ_pos.ne')
    h.1.1.1.1.2

lemma WA_in : inVec2 WA_R WAIv := by
  have h := zg_guards_geom; simp only [Bool.and_eq_true] at h
  exact lineInterIv_sound nIN_in dIN_in nVG_in dVG_in
    (lineInterR_dot_left cross_nIN_nVG_pos.ne') (lineInterR_dot_right cross_nIN_nVG_pos.ne')
    h.1.1.1.2

lemma dual_ineqs :
    0 < lam_R ∧ 0 < mu_R ∧ H0_R.im < 0 ∧ 0 < turn_R.im ∧ 0 < m0_R ∧
    0 < m0_R + dot2 gz_R (I0_R - V_R) ∧ 0 < m0_R + dot2 gz_R (WA_R - V_R) := by
  have h := zg_dual_ok; unfold zgDualOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨pos_of_inIv lam_in h.1.1.1.1.1.1, pos_of_inIv mu_in h.1.1.1.1.1.2,
    neg_of_inIv H0_in.2 h.1.1.1.1.2, pos_of_inIv turn_in.2 h.1.1.1.2,
    pos_of_inIv m0_in h.1.1.2,
    pos_of_inIv (inIv_add m0_in (inIv_v2Dot gz_in (inVec2_sub I0_in V_in))) h.1.2,
    pos_of_inIv (inIv_add m0_in (inIv_v2Dot gz_in (inVec2_sub WA_in V_in))) h.2⟩

lemma sprague_ineqs :
    p_R.im < 0 ∧ 0 < dot2 (-q_R) j_R ∧ 0 < dot2 v_R (Jvec q_R) ∧ 0 < dot2 u_R (Jvec p_R) ∧
    nUZ_R.im < 0 ∧ 0 < dot2 nTZ_R (Jvec q_R) ∧ dot2 nGM_R (Jvec p_R) < 0 ∧
    0 < dot2 nGM_R k_R ∧ 0 < dot2 nIN_R j_R ∧ 0 < dot2 nVG_R k_R := by
  have h := zg_sprague_ok; unfold zgSpragueOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨neg_of_inIv p_in.2 h.1.1.1.1.1.1.1.1.1,
    pos_of_inIv (inIv_v2Dot (inVec2_neg q_in) j_in) h.1.1.1.1.1.1.1.1.2,
    pos_of_inIv (inIv_v2Dot v_in (inVec2_J q_in)) h.1.1.1.1.1.1.1.2,
    pos_of_inIv (inIv_v2Dot u_in (inVec2_J p_in)) h.1.1.1.1.1.1.2,
    neg_of_inIv nUZ_in.2 h.1.1.1.1.1.2,
    pos_of_inIv (inIv_v2Dot nTZ_in (inVec2_J q_in)) h.1.1.1.1.2,
    neg_of_inIv (inIv_v2Dot nGM_in (inVec2_J p_in)) h.1.1.1.2,
    pos_of_inIv (inIv_v2Dot nGM_in k_in) h.1.1.2,
    pos_of_inIv (inIv_v2Dot nIN_in j_in) h.1.2,
    pos_of_inIv (inIv_v2Dot nVG_in k_in) h.2⟩

lemma cone_ineqs :
    0 < cross2 (-u_R) nUZ_R ∧ 0 < cross2 nTZ_R (-q_R) ∧ 0 < cross2 nGM_R p_R ∧
    0 < cross2 v_R nIN_R ∧ 0 < cross2 nVG_R w_R ∧ 0 < cross2 nUZ_R nTZ_R ∧
    0 < cross2 nUZ_R nLL_R ∧ 0 < cross2 nLL_R nTZ_R ∧ 0 < cross2 nIN_R nVG_R := by
  have h := zg_cones_ok; unfold zgConesOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨pos_of_inIv (inIv_v2Cross (inVec2_neg u_in) nUZ_in) h.1.1.1.1.1.1.1.1,
    pos_of_inIv (inIv_v2Cross nTZ_in (inVec2_neg q_in)) h.1.1.1.1.1.1.1.2,
    pos_of_inIv (inIv_v2Cross nGM_in p_in) h.1.1.1.1.1.1.2,
    pos_of_inIv (inIv_v2Cross v_in nIN_in) h.1.1.1.1.1.2,
    pos_of_inIv (inIv_v2Cross nVG_in w_in) h.1.1.1.1.2,
    pos_of_inIv (inIv_v2Cross nUZ_in nTZ_in) h.1.1.1.2,
    pos_of_inIv (inIv_v2Cross nUZ_in nLL_in) h.1.1.2,
    pos_of_inIv (inIv_v2Cross nLL_in nTZ_in) h.1.2,
    pos_of_inIv (inIv_v2Cross nIN_in nVG_in) h.2⟩

lemma ll_ineqs :
    dot2 nUZ_R Te_R < dUZ_R ∧ dot2 nTZ_R Ue_R < dTZ_R ∧
    1 / 2 < dot2 e0_R Te_R ∧ 1 / 2 < dot2 e0_R CLL_R ∧
    1 / 2 < dot2 Eminus_R Ue_R ∧ 1 / 2 < dot2 Eminus_R Te_R ∧ 1 / 2 < dot2 Eminus_R CLL_R ∧
    Ue_R.im < -s0_R ∧ Te_R.im < -s0_R ∧ CLL_R.im < -s0_R ∧
    0 < dot2 (Te_R - Zs_R) (Ue_R - Te_R) ∧ 0 < dot2 (Te_R - Zs_R) (CLL_R - Te_R) := by
  have h := zg_ll_ok; unfold zgLlOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨sub_pos.mp (pos_of_inIv (inIv_sub dUZ_in (inIv_v2Dot nUZ_in Te_in)) h.1.1.1.1.1.1.1.1.1.1.1),
    sub_pos.mp (pos_of_inIv (inIv_sub dTZ_in (inIv_v2Dot nTZ_in Ue_in)) h.1.1.1.1.1.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot e0_in Te_in) inIv_half) h.1.1.1.1.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot e0_in CLL_in) inIv_half) h.1.1.1.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot Eminus_in Ue_in) inIv_half) h.1.1.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot Eminus_in Te_in) inIv_half) h.1.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot Eminus_in CLL_in) inIv_half) h.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_neg s0_in) Ue_in.2) h.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_neg s0_in) Te_in.2) h.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_neg s0_in) CLL_in.2) h.1.1.2),
    pos_of_inIv (inIv_v2Dot (inVec2_sub Te_in Zs_in) (inVec2_sub Ue_in Te_in)) h.1.2,
    pos_of_inIv (inIv_v2Dot (inVec2_sub Te_in Zs_in) (inVec2_sub CLL_in Te_in)) h.2⟩

lemma ll_chord_ineqs :
    0 < dot2 (-p_R) (Jvec f_R) ∧ 0 < l_R.im ∧ 0 < dot2 l_R f_R ∧
    0 < dot2 l_R (Jvec f_R) * dot2 (-p_R) f_R - dot2 l_R f_R * dot2 (-p_R) (Jvec f_R) := by
  have h := zg_ll_chord_ok; unfold zgLlChordOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨pos_of_inIv (inIv_v2Dot (inVec2_neg p_in) (inVec2_J f_in)) h.1.1.1,
    pos_of_inIv l_in.2 h.1.1.2,
    pos_of_inIv (inIv_v2Dot l_in f_in) h.1.2,
    pos_of_inIv (inIv_sub (inIv_mul (inIv_v2Dot l_in (inVec2_J f_in)) (inIv_v2Dot (inVec2_neg p_in) f_in))
      (inIv_mul (inIv_v2Dot l_in f_in) (inIv_v2Dot (inVec2_neg p_in) (inVec2_J f_in)))) h.2⟩

lemma top_ineqs :
    dot2 nIN_R V_R < dIN_R ∧ dot2 nVG_R I0_R < dVG_R ∧
    1 / 2 < dot2 Aminus_R I0_R ∧ 1 / 2 < dot2 Aminus_R V_R ∧ 1 / 2 < dot2 Aminus_R WA_R ∧
    0 < dot2 (I0_R - Q_R) k_R ∧ 0 < dot2 (V_R - Q_R) k_R ∧ 0 < dot2 (WA_R - Q_R) k_R := by
  have h := zg_top_ok; unfold zgTopOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨sub_pos.mp (pos_of_inIv (inIv_sub dIN_in (inIv_v2Dot nIN_in V_in)) h.1.1.1.1.1.1.1),
    sub_pos.mp (pos_of_inIv (inIv_sub dVG_in (inIv_v2Dot nVG_in I0_in)) h.1.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot Aminus_in I0_in) inIv_half) h.1.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot Aminus_in V_in) inIv_half) h.1.1.1.1.2),
    sub_pos.mp (pos_of_inIv (inIv_sub (inIv_v2Dot Aminus_in WA_in) inIv_half) h.1.1.1.2),
    pos_of_inIv (inIv_v2Dot (inVec2_sub I0_in Q_in) k_in) h.1.1.2,
    pos_of_inIv (inIv_v2Dot (inVec2_sub V_in Q_in) k_in) h.1.2,
    pos_of_inIv (inIv_v2Dot (inVec2_sub WA_in Q_in) k_in) h.2⟩


@[inline] def inConeIv (p : ExactPlane) (n1 n2 : Vec2Iv) : Bool :=
  let piv := v2Exact p
  decide ((v2Cross n1 piv).1 ≥ 0) && decide ((v2Cross piv n2).1 ≥ 0)

def checkZgTagged (tp : ExactPlane × Nat) : Bool :=
  let p := tp.1
  let piv := v2Exact p
  match tp.2 with
  | 0 => decide (p.1 = -ONE ∧ p.2.1 = 0 ∧ p.2.2 = ONE / 2)
  | 1 => checkExactArcPlane p ZIv && inConeIv p (v2Neg uIv) nUZIv
  | 2 => checkExactHalfPlane p nLLIv dLLIv
  | 3 => checkExactArcPlane p ZbIv && inConeIv p nTZIv (v2Neg qIv)
  | 4 => checkExactHalfPlane p (v2Neg qIv) HALF_IV
  | 5 => checkExactHalfPlane p (v2Neg vIv) HALF_IV
  | 6 => checkExactHalfPlane p (v2Neg wIv) HALF_IV
  | 7 => checkExactArcPlane p MaIv && inConeIv p nGMIv pIv
  | 8 => checkExactHalfPlane p pIv HALF_IV
  | 9 => decide (p.1 = ONE ∧ p.2.1 = 0 ∧ p.2.2 = ONE / 2)
  | 10 => checkExactHalfPlane p vIv HALF_IV
  | 11 => checkExactArcPlane p NaIv && inConeIv p vIv nINIv
  | 12 => checkExactArcPlane p QIv && inConeIv p nINIv nVGIv &&
          decide ((v2Dot piv I0Iv).2 ≤ p.2.2) && decide ((v2Dot piv VIv).2 ≤ p.2.2)
  | 13 => checkExactArcPlane p QIv && inConeIv p nINIv nVGIv &&
          decide ((v2Dot piv I0Iv).2 ≤ p.2.2) && decide ((v2Dot piv VIv).2 ≤ p.2.2)
  | 14 => checkExactArcPlane p GIv && inConeIv p nVGIv wIv
  | 15 => checkExactHalfPlane p wIv HALF_IV
  | _ => false

theorem zg_tagged_ok : ZG_TAGGED.all checkZgTagged = true := by decide +kernel

end C13b.ZG
