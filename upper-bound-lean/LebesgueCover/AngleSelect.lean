module

public import LebesgueCover.ConstantWidth

/-!
# Angle-Selection Lemma for Antiperiodic Functions (`C_13b`)

Proves that for any continuous `ℓ`-antiperiodic function `g : ℝ → ℝ` (`g (t + ℓ) = -g t`,
`ℓ > 0`) and `0 < δ < ℓ / 2`, there exists `θ ∈ [0, ℓ]` with `g θ = 0` and
`g (θ - δ) * g (θ + δ) ≤ 0` (polygonal odd-count argument adapted from Gu 2026 §1.2, originally licensed under the MIT License; see `THIRD_PARTY_NOTICES.md`).
Applies it to `hexDev M` (`ℓ = π / 3`) to inscribe an orbiform `M` in `regHex` with
`hexDev O (-δ) * hexDev O δ ≤ 0`.
-/

@[expose] public section

open Set Metric Filter Topology Real Classical

namespace C13b.ZG

noncomputable def hexDev (M : Set Plane) (t : ℝ) : ℝ :=
  hAng M t - hAng M (t + Real.pi / 3) + hAng M (t + 2 * Real.pi / 3) - 1 / 2

lemma hexDev_eq_hexDiscrepancy (M : Set Plane) (φ : ℝ) :
    hexDev M (-φ) = hexDiscrepancy M φ := by
  unfold hexDev hexDiscrepancy
  rw [show -φ + Real.pi / 3 = Real.pi / 3 - φ by ring,
      show -φ + 2 * Real.pi / 3 = 2 * Real.pi / 3 - φ by ring]; ring

lemma IsOrbiform.continuous_hexDev {M : Set Plane} (hM : IsOrbiform M) :
    Continuous (hexDev M) := by
  unfold hexDev; have hc := hM.continuous_hAng; fun_prop

lemma IsOrbiform.hexDev_antiperiodic {M : Set Plane} (hM : IsOrbiform M) (t : ℝ) :
    hexDev M (t + Real.pi / 3) = -hexDev M t := by
  unfold hexDev
  rw [show t + Real.pi / 3 + Real.pi / 3 = t + 2 * Real.pi / 3 by ring,
      show t + Real.pi / 3 + 2 * Real.pi / 3 = t + Real.pi by ring]
  linarith [hM.hAng_add_pi t]

lemma IsOrbiform.hexDev_trans {M : Set Plane} (hM : IsOrbiform M) (v : Plane) (t : ℝ) :
    hexDev (transIso v '' M) t = hexDev M t := by
  unfold hexDev
  rw [hM.hAng_trans, hM.hAng_trans, hM.hAng_trans]
  have hlin : dot2 (unitVec t) v - dot2 (unitVec (t + Real.pi / 3)) v +
      dot2 (unitVec (t + 2 * Real.pi / 3)) v = 0 := by
    simp only [dot2_apply, unitVec_re, unitVec_im, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  linarith

lemma IsOrbiform.hexDev_rot {M : Set Plane} (hM : IsOrbiform M) (φ t : ℝ) :
    hexDev (rotIso φ '' M) t = hexDev M (t - φ) := by
  unfold hexDev
  rw [hM.hAng_rot, hM.hAng_rot, hM.hAng_rot,
      show t + Real.pi / 3 - φ = t - φ + Real.pi / 3 by ring,
      show t + 2 * Real.pi / 3 - φ = t - φ + 2 * Real.pi / 3 by ring]

lemma IsOrbiform.hexDev_refl60 {M : Set Plane} (hM : IsOrbiform M) (t : ℝ) :
    hexDev (reflIso (Real.pi / 3) '' M) t = hexDev M (-t) := by
  unfold hexDev
  rw [hM.hAng_refl, hM.hAng_refl, hM.hAng_refl,
      show 2 * (Real.pi / 3) - t = -t + 2 * Real.pi / 3 by ring,
      show 2 * (Real.pi / 3) - (t + Real.pi / 3) = -t + Real.pi / 3 by ring,
      show 2 * (Real.pi / 3) - (t + 2 * Real.pi / 3) = -t by ring]; ring

private lemma antiperiodic_zsmul {g : ℝ → ℝ} {ℓ : ℝ}
    (ha : ∀ t, g (t + ℓ) = -g t) (m : ℤ) (x : ℝ) :
    g (x + m * ℓ) = (-1 : ℝ) ^ m * g x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [show (((a : ℤ) + 1 : ℤ) : ℝ) * ℓ = ((a : ℤ) : ℝ) * ℓ + ℓ by push_cast; ring, ← add_assoc, ha, ih,
        zpow_add₀ (by norm_num), zpow_one]; ring
  | pred a ih =>
    have h1 := ha (x + (-(a : ℝ) - 1) * ℓ)
    rw [show x + (-(a : ℝ) - 1) * ℓ + ℓ = x + (-(a : ℝ)) * ℓ by ring,
        show g (x + (-(a : ℝ)) * ℓ) = (-1 : ℝ) ^ (-(a : ℤ)) * g x by simpa using ih] at h1
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    rw [show (-(a : ℤ) - 1) = (-(a : ℤ)) + (-1) by ring, zpow_add₀ (by norm_num)]
    norm_num at *; linarith

lemma IsOrbiform.hexDev_rot_k {M : Set Plane} (hM : IsOrbiform M) (k : ℤ) (δ : ℝ) :
    hexDev (rotIso (k * (Real.pi / 3)) '' M) (-δ) *
      hexDev (rotIso (k * (Real.pi / 3)) '' M) δ =
      hexDev M (-δ) * hexDev M δ := by
  have ha1 := antiperiodic_zsmul (IsOrbiform.hexDev_antiperiodic hM) (-k) (-δ)
  have ha2 := antiperiodic_zsmul (IsOrbiform.hexDev_antiperiodic hM) (-k) δ
  rw [IsOrbiform.hexDev_rot hM, IsOrbiform.hexDev_rot hM,
      show -δ - k * (Real.pi / 3) = -δ + ((-k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring,
      show δ - k * (Real.pi / 3) = δ + ((-k : ℤ) : ℝ) * (Real.pi / 3) by push_cast; ring,
      ha1, ha2]
  have hsq : (-1 : ℝ) ^ (-k) * (-1 : ℝ) ^ (-k) = 1 := by rw [← mul_zpow]; norm_num
  linear_combination (hexDev M (-δ) * hexDev M δ) * hsq

private lemma odd_deg_symm (Z : Finset ℕ) (R : ℕ → ℕ → Prop)
    (hodd : Odd Z.card) (hrefl : ∀ x ∈ Z, R x x) (hsymm : ∀ x ∈ Z, ∀ y ∈ Z, R x y → R y x) :
    ∃ x ∈ Z, Odd (Z.filter (fun y => R x y)).card := by
  by_contra hall
  push Not at hall
  have hev_sum : Even (∑ x ∈ Z, (Z.filter (fun y => R x y)).card) :=
    Finset.even_sum _ fun x hx => hall x hx
  set P := (Z ×ˢ Z).filter (fun p => p.1 ≠ p.2 ∧ R p.1 p.2)
  set P1 := P.filter (fun p => p.1 < p.2)
  set P2 := P.filter (fun p => p.2 < p.1)
  have hP_card : P.card = P1.card + P2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ⟨a, b⟩
      simp only [P1, P2, P, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h => (lt_or_gt_of_ne h.2.1).imp (⟨h, ·⟩) (⟨h, ·⟩), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
  have hP12 : P1.card = P2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl) ?_
    · rintro ⟨a, b⟩ h; simp only [P1, P2, P, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.1.symm, hsymm a h.1.1.1 b h.1.1.2 h.1.2.2⟩, h.2⟩
    · rintro ⟨a, b⟩ h; simp only [P1, P2, P, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨(b, a), ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2.1.symm, hsymm a h.1.1.1 b h.1.1.2 h.1.2.2⟩, h.2⟩, rfl⟩
  have hrow : ∀ x ∈ Z, (Z.filter (fun y => R x y)).card =
      1 + (Z.filter (fun y => x ≠ y ∧ R x y)).card := by
    intro x hx
    have : Z.filter (fun y => R x y) = insert x (Z.filter (fun y => x ≠ y ∧ R x y)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hxy⟩ => if h : y = x then Or.inl h else Or.inr ⟨hy, Ne.symm h, hxy⟩,
        by rintro (rfl | ⟨hy, _, hxy⟩); exacts [⟨hx, hrefl _ hx⟩, ⟨hy, hxy⟩]⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]; omega
  have hP_sum : P.card = ∑ x ∈ Z, (Z.filter (fun y => x ≠ y ∧ R x y)).card := by
    simp only [P, Finset.card_filter, Finset.sum_product]
  have htot : ∑ x ∈ Z, (Z.filter (fun y => R x y)).card = Z.card + P.card := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hP_sum]
  obtain ⟨a, ha⟩ := hodd; obtain ⟨c, hc⟩ := hev_sum; omega

private lemma sign_change_parity (y : ℤ → ℝ) (hy : ∀ k, y k ≠ 0) (a : ℤ) (m : ℕ) :
    (y a * y (a + m) < 0) ↔
      Odd ((Finset.range m).filter (fun i : ℕ => y (a + (i : ℤ)) * y (a + (i : ℤ) + 1) < 0)).card := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    exact ⟨fun h => by nlinarith [sq_pos_of_ne_zero (hy a)], fun h => absurd h (by decide)⟩
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : m ∉ (Finset.range m).filter (fun i : ℕ => y (a + (i : ℤ)) * y (a + (i : ℤ) + 1) < 0) := by simp
    rw [show a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 by push_cast; ring]
    have ha := hy a; have hm := hy (a + m); have hs := hy (a + m + 1)
    by_cases hc : y (a + m) * y (a + m + 1) < 0
    · simp only [hc, ↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.odd_add_one, ← ih]
      rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hm with h2 | h2 <;>
        rcases lt_or_gt_of_ne hs with h3 | h3 <;> constructor <;> intro h <;> nlinarith only [h1, h2, h3, hc, h]
    · simp only [hc, ↓reduceIte, ← ih]
      rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hm with h2 | h2 <;>
        rcases lt_or_gt_of_ne hs with h3 | h3 <;> constructor <;> intro h <;> nlinarith only [h1, h2, h3, hc, h]

private lemma sign_change_Ico (y : ℤ → ℝ) (hy : ∀ k, y k ≠ 0) {kL kR : ℤ} (hle : kL ≤ kR) :
    (y kL * y kR < 0) ↔ Odd ((Finset.Ico kL kR).filter (fun k : ℤ => y k * y (k + 1) < 0)).card := by
  set m := (kR - kL).toNat
  have hm : kL + (m : ℤ) = kR := by omega
  have hsc := sign_change_parity y hy kL m
  rw [hm] at hsc; rw [hsc]; apply Iff.of_eq; congr 1
  refine Finset.card_bij (fun (i : ℕ) _ => kL + (i : ℤ)) ?_ (fun _ _ _ _ h => by omega) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢; exact ⟨by omega, hi.2⟩
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
    have hke : kL + ((k - kL).toNat : ℤ) = k := by omega
    exact ⟨(k - kL).toNat, ⟨by omega, by rw [hke]; exact hk.2⟩, hke⟩


private noncomputable def plEval (h : ℝ) (y : ℤ → ℝ) (t : ℝ) : ℝ :=
  let k := ⌊t / h⌋; (1 - (t / h - k)) * y k + (t / h - k) * y (k + 1)

private noncomputable def plRoot (h : ℝ) (y : ℤ → ℝ) (k : ℤ) : ℝ :=
  ((k : ℝ) + y k / (y k - y (k + 1))) * h

private lemma seq_anti_zsmul {y : ℤ → ℝ} {n : ℕ} (hant : ∀ k, y (k + n) = -y k) (q k : ℤ) :
    y (k + q * n) = (-1 : ℝ) ^ q * y k := by
  induction q using Int.induction_on with
  | zero => simp
  | succ a ih =>
    rw [show k + ((a : ℤ) + 1) * n = (k + (a : ℤ) * n) + n by ring, hant, ih,
        zpow_add₀ (by norm_num), zpow_one]; ring
  | pred a ih =>
    have h1 := hant (k + (-(a : ℤ) - 1) * n)
    rw [show k + (-(a : ℤ) - 1) * n + n = k + (-(a : ℤ)) * n by ring, ih] at h1
    have hp : (-1 : ℝ) ^ (-(a : ℤ) - 1) = -((-1 : ℝ) ^ (-(a : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [hp]; linarith

private lemma plRoot_mem {h : ℝ} (hh : 0 < h) {y : ℤ → ℝ} (hy : ∀ k, y k ≠ 0)
    {k : ℤ} (hsc : y k * y (k + 1) < 0) :
    (k : ℝ) * h < plRoot h y k ∧ plRoot h y k < ((k : ℝ) + 1) * h ∧
      plEval h y (plRoot h y k) = 0 := by
  have hd : y k - y (k + 1) ≠ 0 := by rcases lt_or_gt_of_ne (hy k) with h1 | h1 <;> nlinarith only [h1, hsc]
  have hs0 : 0 < y k / (y k - y (k + 1)) := by
    rcases lt_or_gt_of_ne (hy k) with h1 | h1
    · exact div_pos_of_neg_of_neg h1 (by nlinarith only [h1, hsc])
    · exact div_pos h1 (by nlinarith only [h1, hsc])
  have hs1 : y k / (y k - y (k + 1)) < 1 := by
    rcases lt_or_gt_of_ne (hy k) with h1 | h1
    · rw [div_lt_one_of_neg (by nlinarith only [h1, hsc])]; nlinarith only [h1, hsc]
    · rw [div_lt_one (by nlinarith only [h1, hsc])]; nlinarith only [h1, hsc]
  have hdiv : plRoot h y k / h = (k : ℝ) + y k / (y k - y (k + 1)) := mul_div_cancel_right₀ _ hh.ne'
  have hfl : ⌊plRoot h y k / h⌋ = k := by rw [hdiv, Int.floor_eq_iff]; constructor <;> linarith
  refine ⟨by unfold plRoot; nlinarith only [hs0, hh], by unfold plRoot; nlinarith only [hs1, hh], ?_⟩
  unfold plEval; dsimp only; rw [hfl, hdiv]; field_simp [hd]; ring

private lemma plRoot_shift {h ℓ : ℝ} {n : ℕ} (hnh : (n : ℝ) * h = ℓ)
    {y : ℤ → ℝ} (hant : ∀ k, y (k + n) = -y k) (q k : ℤ) :
    plRoot h y (k + q * n) = plRoot h y k + (q : ℝ) * ℓ := by
  unfold plRoot
  rw [seq_anti_zsmul hant q k, show k + q * n + 1 = (k + 1) + q * n by ring, seq_anti_zsmul hant q (k + 1)]
  have hs : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero q (by norm_num)
  have hr : (-1 : ℝ) ^ q * y k / ((-1 : ℝ) ^ q * y k - (-1 : ℝ) ^ q * y (k + 1)) =
      y k / (y k - y (k + 1)) := by
    rw [← mul_sub, mul_div_mul_left _ _ hs]
  rw [hr, Int.cast_add, Int.cast_mul, Int.cast_natCast, ← hnh]; ring

private lemma plEval_anti {h ℓ : ℝ} (hh : 0 < h) {n : ℕ} (hnh : (n : ℝ) * h = ℓ)
    {y : ℤ → ℝ} (hant : ∀ k, y (k + n) = -y k) (q : ℤ) (t : ℝ) :
    plEval h y (t + (q : ℝ) * ℓ) = (-1 : ℝ) ^ q * plEval h y t := by
  have hdiv : (t + (q : ℝ) * ℓ) / h = t / h + ((q * n : ℤ) : ℝ) := by
    rw [add_div, Int.cast_mul, Int.cast_natCast, ← hnh,
        show (q : ℝ) * ((n : ℝ) * h) / h = (q : ℝ) * (n : ℝ) by field_simp [hh.ne']]
  have hfl : ⌊(t + (q : ℝ) * ℓ) / h⌋ = ⌊t / h⌋ + q * n := by rw [hdiv, Int.floor_add_intCast]
  unfold plEval; dsimp only
  rw [hfl, hdiv, seq_anti_zsmul hant q, show ⌊t / h⌋ + q * n + 1 = (⌊t / h⌋ + 1) + q * n by ring,
      seq_anti_zsmul hant q]; push_cast; ring

private lemma plEval_cell_sign {h : ℝ} (hh : 0 < h) {y : ℤ → ℝ} (hy : ∀ k, y k ≠ 0)
    (x : ℝ) (hne : y ⌊x / h⌋ * y (⌊x / h⌋ + 1) < 0 → x ≠ plRoot h y ⌊x / h⌋) :
    plEval h y x ≠ 0 ∧ (plEval h y x * y ⌊x / h⌋ < 0 ↔
      y ⌊x / h⌋ * y (⌊x / h⌋ + 1) < 0 ∧ plRoot h y ⌊x / h⌋ < x) := by
  set k := ⌊x / h⌋
  have hs0 : 0 ≤ x / h - k := sub_nonneg.mpr (Int.floor_le (x / h))
  have hs1 : x / h - k < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x / h))
  have hval : plEval h y x = (1 - (x / h - k)) * y k + (x / h - k) * y (k + 1) := rfl
  by_cases hr : y k * y (k + 1) < 0
  · have hd : y k - y (k + 1) ≠ 0 := by rcases lt_or_gt_of_ne (hy k) with h1 | h1 <;> nlinarith only [h1, hr]
    have hfact : plEval h y x = (y k - y (k + 1)) * (plRoot h y k - x) / h := by
      rw [hval]; unfold plRoot; field_simp [hh.ne', hd]; ring
    have hpos : 0 < (y k - y (k + 1)) * y k / h :=
      div_pos (by nlinarith only [sq_pos_of_ne_zero (hy k), hr]) hh
    have hprod : plEval h y x * y k = ((y k - y (k + 1)) * y k / h) * (plRoot h y k - x) := by rw [hfact]; ring
    have hrx : plRoot h y k - x ≠ 0 := sub_ne_zero.mpr (hne hr).symm
    exact ⟨by rw [hfact]; exact div_ne_zero (mul_ne_zero hd hrx) hh.ne',
      by rw [hprod]; exact ⟨fun h1 => ⟨hr, by nlinarith only [h1, hpos]⟩, fun ⟨_, h1⟩ => by nlinarith only [h1, hpos]⟩⟩
  · have hnn : 0 ≤ y k * y (k + 1) := not_lt.mp hr
    have hprod : plEval h y x * y k = (1 - (x / h - k)) * (y k * y k) + (x / h - k) * (y k * y (k + 1)) := by
      rw [hval]; ring
    have hsq : 0 < y k * y k := by simpa [sq] using sq_pos_of_ne_zero (hy k)
    have hp : 0 < plEval h y x * y k := by nlinarith only [hprod, hs0, hs1, hsq, hnn]
    exact ⟨fun hz => by rw [hz, zero_mul] at hp; exact lt_irrefl _ hp,
      ⟨fun h1 => absurd h1 hp.not_gt, fun ⟨h1, _⟩ => absurd h1 hr⟩⟩

private lemma plEval_parity_between {h : ℝ} (hh : 0 < h) {y : ℤ → ℝ} (hy : ∀ k, y k ≠ 0)
    {a b : ℝ} (hab : a < b)
    (hnea : y ⌊a / h⌋ * y (⌊a / h⌋ + 1) < 0 → a ≠ plRoot h y ⌊a / h⌋)
    (hneb : y ⌊b / h⌋ * y (⌊b / h⌋ + 1) < 0 → b ≠ plRoot h y ⌊b / h⌋)
    (hodd : Odd ((Finset.Icc ⌊a / h⌋ ⌊b / h⌋).filter
      (fun k : ℤ => y k * y (k + 1) < 0 ∧ a < plRoot h y k ∧ plRoot h y k < b)).card) :
    plEval h y a * plEval h y b < 0 := by
  set kL := ⌊a / h⌋; set kR := ⌊b / h⌋
  have hle : kL ≤ kR := Int.floor_mono (div_le_div_of_nonneg_right hab.le hh.le)
  have ⟨hna, hsa⟩ := plEval_cell_sign hh hy a hnea
  have ⟨hnb, hsb⟩ := plEval_cell_sign hh hy b hneb
  set S := (Finset.Icc kL kR).filter (fun k : ℤ => y k * y (k + 1) < 0 ∧ a < plRoot h y k ∧ plRoot h y k < b)
  set A := ({kL} : Finset ℤ).filter (fun k : ℤ => y k * y (k + 1) < 0 ∧ plRoot h y k < a)
  set B := (Finset.Ico kL kR).filter (fun k : ℤ => y k * y (k + 1) < 0)
  set C := ({kR} : Finset ℤ).filter (fun k : ℤ => y k * y (k + 1) < 0 ∧ plRoot h y k < b)
  have ha1 : a < ((kL : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (a / h))
  have hb0 : (kR : ℝ) * h ≤ b := (le_div_iff₀ hh).mp (Int.floor_le (b / h))
  have hunion : S ∪ A = B ∪ C := by
    ext k; simp only [S, A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro (⟨⟨h1, h2⟩, hr, hra, hrb⟩ | ⟨rfl, hr, hra⟩)
      · rcases lt_or_eq_of_le h2 with hlt | rfl
        · exact Or.inl ⟨⟨h1, hlt⟩, hr⟩
        · exact Or.inr ⟨rfl, hr, hrb⟩
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨⟨le_rfl, hlt⟩, hr⟩
        · exact Or.inr ⟨heq, hr, hra.trans hab⟩
    · rintro (⟨⟨h1, h2⟩, hr⟩ | ⟨rfl, hr, hrb⟩)
      · have hrm := plRoot_mem hh hy hr
        have hrb : plRoot h y k < b := lt_of_lt_of_le hrm.2.1 (by
          have : (k : ℝ) + 1 ≤ (kR : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ kR)
          nlinarith only [this, hh, hb0])
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · rcases lt_or_gt_of_ne (hnea hr).symm with hlt | hlt
          · exact Or.inr ⟨rfl, hr, hlt⟩
          · exact Or.inl ⟨⟨le_rfl, hle⟩, hr, hlt, hrb⟩
        · have hra : a < plRoot h y k := lt_trans ha1 (lt_of_le_of_lt (by
            have : (kL : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : kL + 1 ≤ k)
            nlinarith only [this, hh]) hrm.1)
          exact Or.inl ⟨⟨h1, h2.le⟩, hr, hra, hrb⟩
      · have hrm := plRoot_mem hh hy hr
        rcases eq_or_lt_of_le hle with heq | hgt
        · rw [← heq] at hr hrb hrm ⊢
          rcases lt_or_gt_of_ne (hnea hr).symm with hlt | hlt
          · exact Or.inr ⟨rfl, hr, hlt⟩
          · exact Or.inl ⟨⟨le_rfl, le_rfl⟩, hr, hlt, hrb⟩
        · have hra : a < plRoot h y kR := lt_trans ha1 (lt_of_le_of_lt (by
            have : (kL : ℝ) + 1 ≤ (kR : ℝ) := by exact_mod_cast (by omega : kL + 1 ≤ kR)
            nlinarith only [this, hh]) hrm.1)
          exact Or.inl ⟨⟨hle, le_rfl⟩, hr, hra, hrb⟩
  have hd1 : Disjoint S A := Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [S, A, Finset.mem_filter] at h1 h2; linarith only [h1.2.2.1, h2.2.2]
  have hd2 : Disjoint B C := Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [B, C, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
  have hcard : S.card + A.card = B.card + C.card := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]
  have hAc1 : plEval h y a * y kL < 0 → A.card = 1 := fun hp => by
    rw [show A = {kL} by ext x; simp only [A, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hsa.mp hp]
    exact Finset.card_singleton kL
  have hAc0 : ¬ plEval h y a * y kL < 0 → A.card = 0 := fun hp => by
    rw [show A = ∅ by ext x; simp only [A, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨rfl, hr⟩; exact hp (hsa.mpr hr)]
    rfl
  have hCc1 : plEval h y b * y kR < 0 → C.card = 1 := fun hp => by
    rw [show C = {kR} by ext x; simp only [C, Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hsb.mp hp]
    exact Finset.card_singleton kR
  have hCc0 : ¬ plEval h y b * y kR < 0 → C.card = 0 := fun hp => by
    rw [show C = ∅ by ext x; simp only [C, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨rfl, hr⟩; exact hp (hsb.mpr hr)]
    rfl
  have hBc := sign_change_Ico y hy hle
  obtain ⟨s, hs⟩ := hodd
  have hs' : S.card = 2 * s + 1 := hs
  have hsq : 0 < y kL ^ 2 * y kR ^ 2 := mul_pos (sq_pos_of_ne_zero (hy kL)) (sq_pos_of_ne_zero (hy kR))
  have hprod_neg : (plEval h y a * y kL) * (y kL * y kR) * (plEval h y b * y kR) < 0 →
      plEval h y a * plEval h y b < 0 := fun hlt => by
    have hid : (plEval h y a * y kL) * (y kL * y kR) * (plEval h y b * y kR) =
        (plEval h y a * plEval h y b) * (y kL ^ 2 * y kR ^ 2) := by ring
    nlinarith only [hlt, hid, hsq]
  have hne1 : plEval h y a * y kL ≠ 0 := mul_ne_zero hna (hy kL)
  have hne2 : y kL * y kR ≠ 0 := mul_ne_zero (hy kL) (hy kR)
  have hne3 : plEval h y b * y kR ≠ 0 := mul_ne_zero hnb (hy kR)
  by_cases h1 : plEval h y a * y kL < 0 <;> by_cases h2 : y kL * y kR < 0 <;> by_cases h3 : plEval h y b * y kR < 0
  · exact hprod_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3)
  · have ha' := hAc1 h1; have hc' := hCc0 h3; obtain ⟨t, ht⟩ := hBc.mp h2; have ht' : B.card = 2 * t + 1 := ht; omega
  · have ha' := hAc1 h1; have hc' := hCc1 h3; obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp (mt hBc.mpr h2); have ht' : B.card = t + t := ht; omega
  · exact hprod_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 (lt_of_le_of_ne (not_lt.mp h2) hne2.symm)) (lt_of_le_of_ne (not_lt.mp h3) hne3.symm))
  · have ha' := hAc0 h1; have hc' := hCc1 h3; obtain ⟨t, ht⟩ := hBc.mp h2; have ht' : B.card = 2 * t + 1 := ht; omega
  · exact hprod_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.mp h1) hne1.symm) h2) (lt_of_le_of_ne (not_lt.mp h3) hne3.symm))
  · exact hprod_neg (mul_neg_of_pos_of_neg (mul_pos (lt_of_le_of_ne (not_lt.mp h1) hne1.symm) (lt_of_le_of_ne (not_lt.mp h2) hne2.symm)) h3)
  · have ha' := hAc0 h1; have hc' := hCc0 h3; obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp (mt hBc.mpr h2); have ht' : B.card = t + t := ht; omega

private lemma pl_angle_select {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < ℓ / 2)
    {n : ℕ} (hn : 0 < n) (y : ℤ → ℝ) (hy : ∀ k, y k ≠ 0) (hant : ∀ k, y (k + n) = -y k) :
    ∃ θ ∈ Icc (0 : ℝ) ℓ, plEval (ℓ / n) y θ = 0 ∧
      plEval (ℓ / n) y (θ - δ) * plEval (ℓ / n) y (θ + δ) ≤ 0 := by
  set h := ℓ / n
  have hh : 0 < h := div_pos hℓ (by exact_mod_cast hn)
  have hnh : (n : ℝ) * h = ℓ := mul_div_cancel₀ ℓ (by exact_mod_cast hn.ne')
  let Z : Finset ℕ := (Finset.range n).filter (fun i : ℕ => y (i : ℤ) * y ((i : ℤ) + 1) < 0)
  have hZ_odd : Odd Z.card := by
    have h0n : y 0 * y ((0 : ℤ) + n) < 0 := by rw [hant]; nlinarith only [sq_pos_of_ne_zero (hy 0)]
    simpa [Z] using (sign_change_parity y hy 0 n).mp h0n
  have hZ_in : ∀ i ∈ Z, 0 < plRoot h y i ∧ plRoot h y i < ℓ ∧ plEval h y (plRoot h y i) = 0 := by
    intro i hi; simp only [Z, Finset.mem_filter, Finset.mem_range] at hi
    have hrm := plRoot_mem hh hy hi.2
    have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have h1 : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi.1
    rw [Int.cast_natCast] at hrm
    exact ⟨lt_of_le_of_lt (by nlinarith only [h0, hh]) hrm.1,
      lt_of_lt_of_le hrm.2.1 (by nlinarith only [h1, hh, hnh]), hrm.2.2⟩
  let dmod (u v : ℝ) : ℝ := min |u - v| (ℓ - |u - v|)
  have hdmod_zero : ∀ t, plEval h y t = 0 → ∀ q : ℤ, plEval h y (t + q * ℓ) = 0 := fun t ht q => by
    rw [plEval_anti hh hnh hant q t, ht, mul_zero]
  by_cases hhit : ∃ i ∈ Z, ∃ j ∈ Z, dmod (plRoot h y i) (plRoot h y j) = δ
  · obtain ⟨i, hi, j, hj, hd⟩ := hhit
    obtain ⟨hri0, hri1, hriz⟩ := hZ_in i hi
    obtain ⟨_, _, hrjz⟩ := hZ_in j hj
    refine ⟨plRoot h y i, ⟨hri0.le, hri1.le⟩, hriz, ?_⟩
    rcases (min_eq_iff.mp hd).imp And.left And.left with he | he
    · rcases eq_or_eq_neg_of_abs_eq he with h1 | h1
      · rw [show plRoot h y i - δ = plRoot h y j by linarith, hrjz, zero_mul]
      · rw [show plRoot h y i + δ = plRoot h y j by linarith, hrjz, mul_zero]
    · rcases eq_or_eq_neg_of_abs_eq (show |plRoot h y i - plRoot h y j| = ℓ - δ by linarith) with h1 | h1
      · rw [show plRoot h y i + δ = plRoot h y j + (1 : ℤ) * ℓ by push_cast; linarith, hdmod_zero _ hrjz 1, mul_zero]
      · rw [show plRoot h y i - δ = plRoot h y j + (-1 : ℤ) * ℓ by push_cast; linarith, hdmod_zero _ hrjz (-1), zero_mul]
  · push Not at hhit
    obtain ⟨i, hi, hodd_i⟩ := odd_deg_symm Z (fun a b => dmod (plRoot h y a) (plRoot h y b) < δ) hZ_odd
      (fun x _ => by simp [dmod, hδ0])
      (fun x _ y' _ hxy => by simpa [dmod, abs_sub_comm] using hxy)
    obtain ⟨hθ0, hθ1, hθz⟩ := hZ_in i hi
    set θ := plRoot h y i
    set a := θ - δ; set b := θ + δ
    have hmod_root : ∀ k : ℤ, y k * y (k + 1) < 0 →
        ∃ j ∈ Z, ∃ q : ℤ, k = (j : ℤ) + q * n ∧ plRoot h y k = plRoot h y j + q * ℓ := by
      intro k hk
      set j := (k % (n : ℤ)).toNat; set q := k / (n : ℤ)
      have hj0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by exact_mod_cast hn.ne')
      have hjlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k (by exact_mod_cast hn)
      have hkj : k = (j : ℤ) + q * n := by
        have hm := Int.emod_add_mul_ediv k n
        have hr : (j : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hj0
        have : (n : ℤ) * q = q * (n : ℤ) := mul_comm _ _
        linarith
      have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_zpow]; norm_num
      have hkj1 : k + 1 = ((j : ℤ) + 1) + q * n := by omega
      have hjr : y j * y ((j : ℤ) + 1) < 0 := by
        rw [hkj, seq_anti_zsmul hant q] at hk
        rw [show (j : ℤ) + q * n + 1 = ((j : ℤ) + 1) + q * n by ring, seq_anti_zsmul hant q] at hk
        have : ((-1 : ℝ) ^ q * y j) * ((-1 : ℝ) ^ q * y ((j : ℤ) + 1)) =
            ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * (y j * y ((j : ℤ) + 1)) := by ring
        rw [this, hsq, one_mul] at hk; exact hk
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjr⟩, q, hkj, ?_⟩
      rw [hkj, plRoot_shift hnh hant q j]
    have hno_hit : ∀ s ∈ ({-δ, δ} : Set ℝ), ∀ k : ℤ, y k * y (k + 1) < 0 → θ + s ≠ plRoot h y k := by
      intro s hs k hk heq
      obtain ⟨j, hj, q, _, hrk⟩ := hmod_root k hk
      obtain ⟨hrj0, hrj1, _⟩ := hZ_in j hj
      have hs' : s = -δ ∨ s = δ := hs
      have hqR1 : (-2 : ℝ) < (q : ℝ) := by rcases hs' with rfl | rfl <;> nlinarith only [heq, hrk, hθ0, hθ1, hrj0, hrj1, hδ0, hδ1, hℓ]
      have hqR2 : (q : ℝ) < (2 : ℝ) := by rcases hs' with rfl | rfl <;> nlinarith only [heq, hrk, hθ0, hθ1, hrj0, hrj1, hδ0, hδ1, hℓ]
      have hq : q = -1 ∨ q = 0 ∨ q = 1 := by
        have : (-2 : ℤ) < q := by exact_mod_cast hqR1
        have : q < 2 := by exact_mod_cast hqR2
        omega
      apply hhit i hi j hj; unfold dmod
      rcases hq with rfl | rfl | rfl <;> rcases hs' with hs' | hs' <;> (push_cast at hrk; rw [hs'] at heq)
      · rw [show θ - plRoot h y j = δ - ℓ by linarith, abs_of_neg (by linarith), min_eq_right (by linarith)]; linarith
      · linarith
      · rw [show θ - plRoot h y j = δ by linarith, abs_of_pos hδ0]; exact min_eq_left (by linarith)
      · rw [show θ - plRoot h y j = -δ by linarith, abs_neg, abs_of_pos hδ0]; exact min_eq_left (by linarith)
      · linarith
      · rw [show θ - plRoot h y j = ℓ - δ by linarith, abs_of_pos (by linarith), min_eq_right (by linarith)]; linarith
    set S := (Finset.Icc ⌊a / h⌋ ⌊b / h⌋).filter
      (fun k : ℤ => y k * y (k + 1) < 0 ∧ a < plRoot h y k ∧ plRoot h y k < b)
    set N : Finset ℕ := Z.filter (fun j : ℕ => dmod θ (plRoot h y (j : ℤ)) < δ)
    have hcard_eq : S.card = N.card := by
      refine Finset.card_bij (fun k _ => (k % (n : ℤ)).toNat) ?_ ?_ ?_
      · intro k hk; simp only [S, Finset.mem_filter] at hk
        obtain ⟨j, hj, q, hkj, hrk⟩ := hmod_root k hk.2.1
        have hjeq : (k % (n : ℤ)).toNat = j := by
          have hjlt : j < n := (Finset.mem_filter.mp hj |> And.left |> Finset.mem_range.mp)
          rw [hkj, show (j : ℤ) + q * n = (j : ℤ) + n * q by ring, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rw [hjeq]; refine Finset.mem_filter.mpr ⟨hj, ?_⟩
        obtain ⟨hrj0, hrj1, _⟩ := hZ_in j hj
        have hqR1 : (-2 : ℝ) < (q : ℝ) := by nlinarith only [hk.2.2.1, hrk, hθ0, hθ1, hrj0, hrj1, hδ0, hδ1, hℓ]
        have hqR2 : (q : ℝ) < (2 : ℝ) := by nlinarith only [hk.2.2.2, hrk, hθ0, hθ1, hrj0, hrj1, hδ0, hδ1, hℓ]
        have hq : q = -1 ∨ q = 0 ∨ q = 1 := by
          have : (-2 : ℤ) < q := by exact_mod_cast hqR1
          have : q < 2 := by exact_mod_cast hqR2
          omega
        unfold dmod
        rcases hq with rfl | rfl | rfl <;> push_cast at hrk
        · exact lt_of_le_of_lt (min_le_right _ _) (by rw [abs_of_neg (by linarith)]; linarith)
        · exact lt_of_le_of_lt (min_le_left _ _) (abs_lt.mpr ⟨by linarith, by linarith⟩)
        · exact lt_of_le_of_lt (min_le_right _ _) (by rw [abs_of_pos (by linarith)]; linarith)
      · intro k1 hk1 k2 hk2 hmod_eq
        simp only [S, Finset.mem_filter] at hk1 hk2
        have hn1 : 0 ≤ k1 % (n : ℤ) := Int.emod_nonneg k1 (by exact_mod_cast hn.ne')
        have hn2 : 0 ≤ k2 % (n : ℤ) := Int.emod_nonneg k2 (by exact_mod_cast hn.ne')
        set q := (k1 - k2) / (n : ℤ)
        have hdiff : k1 = k2 + q * n := by
          have hm1 : k1 % (n : ℤ) = k2 % (n : ℤ) := by omega
          have hm : (k1 - k2) % (n : ℤ) = 0 := by rw [Int.sub_emod, hm1, sub_self, Int.zero_emod]
          have he := Int.emod_add_mul_ediv (k1 - k2) n
          have hc : (n : ℤ) * q = q * (n : ℤ) := mul_comm _ _
          linarith
        have hr := plRoot_shift hnh hant q k2
        rw [← hdiff] at hr
        have hq1 : (-1 : ℝ) < (q : ℝ) := by nlinarith only [hr, hk1.2.2.1, hk2.2.2.2, hδ1, hℓ]
        have hq2 : (q : ℝ) < (1 : ℝ) := by nlinarith only [hr, hk1.2.2.2, hk2.2.2.1, hδ1, hℓ]
        have hq1Z : (-1 : ℤ) < q := by exact_mod_cast hq1
        have hq2Z : q < 1 := by exact_mod_cast hq2
        have hq0 : q = 0 := by omega
        rw [hq0, zero_mul, add_zero] at hdiff; exact hdiff
      · intro j hj; simp only [N, Finset.mem_filter] at hj
        have hjr : y j * y ((j : ℤ) + 1) < 0 := (Finset.mem_filter.mp hj.1).2
        have hjlt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj.1).1
        have hpick : ∀ q : ℤ, a < plRoot h y j + q * ℓ → plRoot h y j + q * ℓ < b →
            ∃ k ∈ S, (k % (n : ℤ)).toNat = j := by
          intro q hqa hqb
          refine ⟨(j : ℤ) + q * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
          · have hrm := plRoot_mem hh hy hjr
            have hrm2 : plRoot h y j < ((j : ℝ) + 1) * h := by simpa using hrm.2.1
            have h1 : a < (((j : ℤ) + q * n + 1 : ℤ) : ℝ) * h := by
              have : (((j : ℤ) + q * n + 1 : ℤ) : ℝ) * h = ((j : ℝ) + 1) * h + (q : ℝ) * ((n : ℝ) * h) := by push_cast; ring
              rw [this, hnh]; linarith
            have h2 : (⌊a / h⌋ : ℝ) < (((j : ℤ) + q * n + 1 : ℤ) : ℝ) := lt_of_le_of_lt (Int.floor_le _) ((div_lt_iff₀ hh).mpr h1)
            have h3 : ⌊a / h⌋ < (j : ℤ) + q * n + 1 := by exact_mod_cast h2
            omega
          · have hrm := plRoot_mem hh hy hjr
            have hrm1 : (j : ℝ) * h < plRoot h y j := by simpa using hrm.1
            have h1 : (((j : ℤ) + q * n : ℤ) : ℝ) * h ≤ b := by
              have : (((j : ℤ) + q * n : ℤ) : ℝ) * h = (j : ℝ) * h + (q : ℝ) * ((n : ℝ) * h) := by push_cast; ring
              rw [this, hnh]; linarith
            exact Int.le_floor.mpr ((le_div_iff₀ hh).mpr h1)
          · rw [seq_anti_zsmul hant q, show (j : ℤ) + q * n + 1 = ((j : ℤ) + 1) + q * n by ring, seq_anti_zsmul hant q]
            have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_zpow]; norm_num
            have : ((-1 : ℝ) ^ q * y j) * ((-1 : ℝ) ^ q * y ((j : ℤ) + 1)) =
                ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * (y j * y ((j : ℤ) + 1)) := by ring
            rw [this, hsq, one_mul]; exact hjr
          · rwa [plRoot_shift hnh hant]
          · rwa [plRoot_shift hnh hant]
          · rw [show (j : ℤ) + q * n = (j : ℤ) + n * q by ring, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt (by omega) (by omega)]; omega
        obtain ⟨hrj0, hrj1, _⟩ := hZ_in j hj.1
        unfold dmod at hj
        rcases min_lt_iff.mp hj.2 with h1 | h1
        · rcases abs_lt.mp h1 with ⟨_, _⟩
          obtain ⟨k, hk, hke⟩ := hpick 0 (by push_cast; linarith) (by push_cast; linarith)
          exact ⟨k, hk, hke⟩
        · rcases le_or_gt 0 (θ - plRoot h y j) with hnn | hneg
          · rw [abs_of_nonneg hnn] at h1
            obtain ⟨k, hk, hke⟩ := hpick 1 (by push_cast; linarith) (by push_cast; linarith)
            exact ⟨k, hk, hke⟩
          · rw [abs_of_neg hneg] at h1
            obtain ⟨k, hk, hke⟩ := hpick (-1) (by push_cast; linarith) (by push_cast; linarith)
            exact ⟨k, hk, hke⟩
    refine ⟨θ, ⟨hθ0.le, hθ1.le⟩, hθz, (plEval_parity_between hh hy (by linarith : a < b) ?_ ?_ (hcard_eq.symm ▸ hodd_i)).le⟩
    · intro hk; simpa [a, sub_eq_add_neg] using hno_hit (-δ) (Or.inl rfl) ⌊a / h⌋ hk
    · intro hk; exact hno_hit δ (Or.inr rfl) ⌊b / h⌋ hk

private noncomputable def yPert (g : ℝ → ℝ) (ℓ : ℝ) (nn : ℕ) (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ (k / (nn : ℤ)) *
    (let v := g (((k % (nn : ℤ)).toNat : ℝ) * (ℓ / nn)); if v = 0 then (1 / (nn : ℝ)) else v)

theorem exists_zero_opp_sign {g : ℝ → ℝ} {ℓ δ : ℝ}
    (hcont : Continuous g) (hant : ∀ t, g (t + ℓ) = -g t)
    (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < ℓ / 2) :
    ∃ θ ∈ Icc (0 : ℝ) ℓ, g θ = 0 ∧ g (θ - δ) * g (θ + δ) ≤ 0 := by
  have hunif : UniformContinuousOn g (Icc (0 : ℝ) ℓ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  have hstep : ∀ n : ℕ, ∃ θ ∈ Icc (0 : ℝ) ℓ,
      plEval (ℓ / (n + 1 : ℕ)) (yPert g ℓ (n + 1)) θ = 0 ∧
      plEval (ℓ / (n + 1 : ℕ)) (yPert g ℓ (n + 1)) (θ - δ) *
        plEval (ℓ / (n + 1 : ℕ)) (yPert g ℓ (n + 1)) (θ + δ) ≤ 0 := by
    intro n
    set nn := n + 1
    refine pl_angle_select hℓ hδ0 hδ1 (Nat.succ_pos n) (yPert g ℓ nn) ?_ ?_
    · intro k; unfold yPert
      refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) ?_
      dsimp only; split_ifs with hv; exacts [by positivity, hv]
    · intro k; unfold yPert
      have hne : (nn : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hdn : (k + nn) / (nn : ℤ) = k / nn + 1 := by
        rw [show k + (nn : ℤ) = k + 1 * (nn : ℤ) by ring, Int.add_mul_ediv_right _ _ hne]
      rw [hdn, Int.add_emod_right, zpow_add₀ (by norm_num), zpow_one]; ring
  choose θ_seq hθ_mem hθ_z hθ_p using hstep
  obtain ⟨θ, hθI, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hθ_mem
  have herr : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      |plEval (ℓ / (n + 1 : ℕ)) (yPert g ℓ (n + 1)) x - g x| ≤ ε := by
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨η, hη0, hη⟩ := hunif (ε / 2) (by linarith)
    obtain ⟨N1, hN1⟩ := exists_nat_gt (ℓ / η)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N1 N2, fun n hn x => ?_⟩
    set nn := n + 1; set h := ℓ / (nn : ℝ)
    have hnn_pos : (0 : ℝ) < (nn : ℝ) := by positivity
    have hnn_eq : (nn : ℝ) = (n : ℝ) + 1 := by simp [nn]
    have hh_pos : 0 < h := div_pos hℓ hnn_pos
    have hnh : (nn : ℝ) * h = ℓ := mul_div_cancel₀ ℓ hnn_pos.ne'
    have h1 : h < η := by
      have : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      rw [div_lt_iff₀ hη0] at hN1; rw [div_lt_iff₀ hnn_pos]; nlinarith only [this, hnn_eq, hN1, hη0]
    have h2 : 1 / (nn : ℝ) < ε / 2 := by
      have : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      rw [div_lt_iff₀ hε] at hN2; rw [div_lt_div_iff₀ hnn_pos two_pos]; nlinarith only [this, hnn_eq, hN2, hε]
    have hy_close : ∀ j : ℤ, |yPert g ℓ nn j - g ((j : ℝ) * h)| ≤ 1 / (nn : ℝ) := by
      intro j; set r := (j % (nn : ℤ)).toNat; set qj := j / (nn : ℤ)
      have hm0 : 0 ≤ j % (nn : ℤ) := Int.emod_nonneg j (by omega)
      have hjr : j = (r : ℤ) + qj * nn := by
        have hm := Int.emod_add_mul_ediv j nn
        have hr : (r : ℤ) = j % (nn : ℤ) := Int.toNat_of_nonneg hm0
        have hc : (nn : ℤ) * qj = qj * (nn : ℤ) := mul_comm _ _
        linarith
      have hge : g ((j : ℝ) * h) = (-1 : ℝ) ^ qj * g ((r : ℝ) * h) := by
        rw [show (j : ℝ) * h = (r : ℝ) * h + (qj : ℤ) * ℓ by
          have : (j : ℝ) = (r : ℝ) + (qj : ℝ) * (nn : ℝ) := by exact_mod_cast hjr
          rw [this, ← hnh]; ring]
        exact antiperiodic_zsmul hant qj _
      unfold yPert; dsimp only; rw [hge, ← mul_sub, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      split_ifs with hv
      · rw [hv, sub_zero, abs_of_pos (by positivity)]
      · rw [sub_self, abs_zero]; positivity
    set q := ⌊x / ℓ⌋; set x' := x - (q : ℝ) * ℓ
    have hx'0 : 0 ≤ x' := by have := (le_div_iff₀ hℓ).mp (Int.floor_le (x / ℓ)); linarith
    have hx'1 : x' < ℓ := by have := (div_lt_iff₀ hℓ).mp (Int.lt_floor_add_one (x / ℓ)); linarith
    set k := ⌊x' / h⌋; set s := x' / h - (k : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le _)
    have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (div_nonneg hx'0 hh_pos.le)
    have hkn : k < (nn : ℤ) := by
      have : x' / h < (nn : ℝ) := (div_lt_iff₀ hh_pos).mpr (by linarith)
      exact_mod_cast lt_of_le_of_lt (Int.floor_le _) this
    have hk0R : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk1R : (k : ℝ) + 1 ≤ (nn : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ (nn : ℤ))
    have hdk : |g ((k : ℝ) * h) - g x'| < ε / 2 := by
      have hm := hη ((k : ℝ) * h) ⟨by nlinarith only [hk0R, hh_pos], by nlinarith only [hk1R, hh_pos, hnh]⟩ x' ⟨hx'0, hx'1.le⟩
      rw [Real.dist_eq, Real.dist_eq] at hm
      exact hm (abs_lt.mpr ⟨by have := (div_lt_iff₀ hh_pos).mp (sub_lt_iff_lt_add'.mp hs1); linarith,
        by have := (le_div_iff₀ hh_pos).mp (sub_nonneg.mp hs0); linarith⟩)
    have hdk1 : |g (((k + 1 : ℤ) : ℝ) * h) - g x'| < ε / 2 := by
      have hm := hη (((k + 1 : ℤ) : ℝ) * h) ⟨by push_cast; nlinarith only [hk0R, hh_pos], by push_cast; nlinarith only [hk1R, hh_pos, hnh]⟩ x' ⟨hx'0, hx'1.le⟩
      rw [Real.dist_eq, Real.dist_eq] at hm
      exact hm (abs_lt.mpr ⟨by have := (div_lt_iff₀ hh_pos).mp (sub_lt_iff_lt_add'.mp hs1); push_cast; linarith,
        by have := (le_div_iff₀ hh_pos).mp (sub_nonneg.mp hs0); push_cast; linarith⟩)
    have hy_ant : ∀ j, yPert g ℓ nn (j + nn) = -yPert g ℓ nn j := fun j => by
      unfold yPert
      have hdn : (j + nn) / (nn : ℤ) = j / nn + 1 := by
        rw [show j + (nn : ℤ) = j + 1 * (nn : ℤ) by ring, Int.add_mul_ediv_right _ _ (by omega)]
      rw [hdn, Int.add_emod_right, zpow_add₀ (by norm_num), zpow_one]; ring
    have hx_eq : x = x' + (q : ℝ) * ℓ := by dsimp [x']; ring
    rw [hx_eq, plEval_anti hh_pos hnh hy_ant q x', antiperiodic_zsmul hant q x', ← mul_sub,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hdiff : plEval h (yPert g ℓ nn) x' - g x' =
        (1 - s) * ((yPert g ℓ nn k - g ((k : ℝ) * h)) + (g ((k : ℝ) * h) - g x')) +
        s * ((yPert g ℓ nn (k + 1) - g (((k + 1 : ℤ) : ℝ) * h)) + (g (((k + 1 : ℤ) : ℝ) * h) - g x')) := by
      unfold plEval; dsimp only [k, s]; ring
    rw [hdiff]
    have b1 : |(yPert g ℓ nn k - g ((k : ℝ) * h)) + (g ((k : ℝ) * h) - g x')| ≤ ε :=
      (abs_add_le _ _).trans (by linarith only [hy_close k, hdk, h2])
    have b2 : |(yPert g ℓ nn (k + 1) - g (((k + 1 : ℤ) : ℝ) * h)) + (g (((k + 1 : ℤ) : ℝ) * h) - g x')| ≤ ε :=
      (abs_add_le _ _).trans (by linarith only [hy_close (k + 1), hdk1, h2])
    have btot : |(1 - s) * ((yPert g ℓ nn k - g ((k : ℝ) * h)) + (g ((k : ℝ) * h) - g x')) +
        s * ((yPert g ℓ nn (k + 1) - g (((k + 1 : ℤ) : ℝ) * h)) + (g (((k + 1 : ℤ) : ℝ) * h) - g x'))| ≤
        (1 - s) * ε + s * ε := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hs1]), abs_of_nonneg hs0]
      nlinarith only [b1, b2, hs0, hs1]
    linarith only [btot]
  have hlim_pt : ∀ c : ℝ, Tendsto (fun m => plEval (ℓ / (φ m + 1 : ℕ)) (yPert g ℓ (φ m + 1)) (θ_seq (φ m) + c))
      atTop (𝓝 (g (θ + c))) := by
    intro c
    have hg_lim : Tendsto (fun m => g (θ_seq (φ m) + c)) atTop (𝓝 (g (θ + c))) :=
      (hcont.tendsto (θ + c)).comp (hφ_lim.add_const c)
    rw [Metric.tendsto_atTop] at hg_lim ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := herr (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := hg_lim (ε / 2) (by linarith)
    refine ⟨max N1 N2, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have e1 := hN1 (φ m) (le_trans (le_trans (le_max_left _ _) hm) (hφ_mono.id_le m)) (θ_seq (φ m) + c)
    have e2 := hN2 m (le_trans (le_max_right _ _) hm); rw [Real.dist_eq] at e2
    exact lt_of_le_of_lt (abs_sub_le _ (g (θ_seq (φ m) + c)) _) (by linarith only [e1, e2])
  have hz0 : g θ = 0 := by
    have hL := hlim_pt 0; simp only [add_zero] at hL
    have hzseq : (fun m => plEval (ℓ / (φ m + 1 : ℕ)) (yPert g ℓ (φ m + 1)) (θ_seq (φ m))) = fun _ => 0 :=
      funext fun m => hθ_z (φ m)
    rw [hzseq] at hL
    exact tendsto_nhds_unique hL tendsto_const_nhds
  have hp0 : g (θ - δ) * g (θ + δ) ≤ 0 := by
    have hL := (hlim_pt (-δ)).mul (hlim_pt δ); simp only [← sub_eq_add_neg] at hL
    exact le_of_tendsto hL (Eventually.of_forall fun m => hθ_p (φ m))
  exact ⟨θ, hθI, hz0, hp0⟩

theorem IsOrbiform.exists_balanced_in_regHex {M : Set Plane} (hM : IsOrbiform M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 6) :
    ∃ g : Plane ≃ᵢ Plane, g '' M ⊆ regHex ∧ hexDev (g '' M) (-δ) * hexDev (g '' M) δ ≤ 0 := by
  obtain ⟨θ, _, hθ0, hθp⟩ := exists_zero_opp_sign (ℓ := Real.pi / 3)
    (IsOrbiform.continuous_hexDev hM) (IsOrbiform.hexDev_antiperiodic hM)
    (by positivity) hδ0 (by linarith)
  have hdisc : hexDiscrepancy M (-θ) = 0 := by rwa [← hexDev_eq_hexDiscrepancy, neg_neg]
  obtain ⟨t, hsub, _, _⟩ := hM.inscribed_regHex_of_discrepancy_zero hdisc
  refine ⟨(rotIso (-θ)).trans (transIso t), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hsub ⟨rotIso (-θ) x, ⟨x, hx, rfl⟩, rfl⟩
  · have himg : ((rotIso (-θ)).trans (transIso t)) '' M = transIso t '' (rotIso (-θ) '' M) := by
      ext z; simp [mem_image]
    rw [himg, IsOrbiform.hexDev_trans (hM.image_isometry _), IsOrbiform.hexDev_trans (hM.image_isometry _),
        IsOrbiform.hexDev_rot hM, IsOrbiform.hexDev_rot hM,
        show -δ - -θ = θ - δ by ring, show δ - -θ = θ + δ by ring]
    exact hθp

end C13b.ZG
