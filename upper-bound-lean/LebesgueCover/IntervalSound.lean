module

public import LebesgueCover.IntervalCore
public import LebesgueCover.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


@[expose] public section

open Real Complex

namespace C13b


def inIv (x : ℝ) (a : Iv) : Prop :=
  (a.1 : ℝ) / (ONE : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ) / (ONE : ℝ)

def inVec2 (p : Plane) (v : Vec2Iv) : Prop :=
  inIv p.re v.1 ∧ inIv p.im v.2

lemma one_pos_R : (0 : ℝ) < (ONE : ℝ) := by unfold ONE; norm_num

lemma inIv_le {x : ℝ} {a : Iv} (h : inIv x a) : a.1 ≤ a.2 := by
  have h1 : (a.1 : ℝ) / (ONE : ℝ) ≤ (a.2 : ℝ) / (ONE : ℝ) := h.1.trans h.2
  have h2 : (a.1 : ℝ) ≤ (a.2 : ℝ) := (div_le_div_iff_of_pos_right one_pos_R).mp h1
  exact_mod_cast h2

lemma divFloorNat_le (a : Int) {d : Nat} (hd : 0 < d) :
    ((divFloorNat a d : Int) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  cases a with
  | ofNat n =>
    simp only [divFloorNat, Int.ofNat_eq_natCast, Int.cast_natCast]
    have h : n / d * d ≤ n := Nat.div_mul_le_self n d
    exact_mod_cast h
  | negSucc n =>
    simp only [divFloorNat, Int.cast_negSucc]
    have h1 : n < (n / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := n) hd
      linarith [Nat.add_mul (n / d) 1 d]
    have h1R : (n : ℝ) + 1 ≤ ((n / d : ℕ) + 1 : ℝ) * (d : ℝ) := by
      have : n + 1 ≤ (n / d + 1) * d := h1
      exact_mod_cast this
    push_cast at h1R ⊢
    nlinarith only [h1R]

lemma le_divCeilNat (a : Int) {d : Nat} (hd : 0 < d) :
    (a : ℝ) ≤ ((divCeilNat a d : Int) : ℝ) * (d : ℝ) := by
  have h := divFloorNat_le (-a) hd
  unfold divCeilNat
  push_cast at h ⊢
  linarith

lemma divFloor_le (a : Int) : ((divFloor a : Int) : ℝ) * (ONE : ℝ) ≤ (a : ℝ) := by
  have h := divFloorNat_le a (d := ONE_NAT) (by decide)
  simpa [divFloor, ONE, ONE_NAT] using h

lemma le_divCeil (a : Int) : (a : ℝ) ≤ ((divCeil a : Int) : ℝ) * (ONE : ℝ) := by
  have h := le_divCeilNat a (d := ONE_NAT) (by decide)
  simpa [divCeil, divCeilNat, ONE, ONE_NAT] using h

lemma inIv_zero : inIv 0 ZERO_IV := by unfold inIv ZERO_IV ONE; norm_num
lemma inIv_one : inIv 1 ONE_IV := by unfold inIv ONE_IV ONE; norm_num
lemma inIv_half : inIv (1 / 2) HALF_IV := by unfold inIv HALF_IV ONE; norm_num

lemma inIv_rat (num : Int) {den : Nat} (hd : 0 < den) :
    inIv ((num : ℝ) / (den : ℝ)) (ivRat num den) := by
  have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd
  have hO := one_pos_R
  unfold inIv ivRat
  dsimp only
  have hlo := divFloorNat_le (num * ONE) hd
  have hhi := le_divCeilNat (num * ONE) hd
  push_cast at hlo hhi
  constructor
  · rw [div_le_div_iff₀ hO hdR]; linarith
  · rw [div_le_div_iff₀ hdR hO]; linarith

lemma inIv_add {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x + y) (ivAdd a b) := by
  unfold inIv ivAdd at *; push_cast; constructor <;>
  · rw [add_div]; linarith

lemma inIv_sub {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x - y) (ivSub a b) := by
  unfold inIv ivSub at *; push_cast; constructor <;>
  · rw [sub_div]; linarith

lemma inIv_neg {x : ℝ} {a : Iv} (hx : inIv x a) : inIv (-x) (ivNeg a) := by
  unfold inIv ivNeg at *; push_cast; constructor <;>
  · rw [neg_div]; linarith

lemma inIv_union_left {x : ℝ} {a b : Iv} (hx : inIv x a) : inIv x (ivUnion a b) := by
  unfold inIv ivUnion at *; dsimp only
  have hO := one_pos_R
  constructor
  · split_ifs with h
    · exact hx.1
    · have : (b.1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h))
      exact (div_le_div_iff_of_pos_right hO).mpr this |>.trans hx.1
  · split_ifs with h
    · exact hx.2
    · have : (a.2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h))
      exact hx.2.trans ((div_le_div_iff_of_pos_right hO).mpr this)

lemma inIv_union_right {x : ℝ} {a b : Iv} (hx : inIv x b) : inIv x (ivUnion a b) := by
  unfold inIv ivUnion at *; dsimp only
  have hO := one_pos_R
  constructor
  · split_ifs with h
    · have : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast h
      exact (div_le_div_iff_of_pos_right hO).mpr this |>.trans hx.1
    · exact hx.1
  · split_ifs with h
    · have : (b.2 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast h
      exact hx.2.trans ((div_le_div_iff_of_pos_right hO).mpr this)
    · exact hx.2

lemma inIv_scaleInt {x : ℝ} {a : Iv} (hx : inIv x a) (k : Int) :
    inIv (x * (k : ℝ)) (ivScaleInt a k) := by
  unfold inIv ivScaleInt at *
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; rw [mul_div_right_comm, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 hkR, mul_le_mul_of_nonneg_right hx.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hk))
    push_cast; rw [mul_div_right_comm, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonpos_right hx.2 hkR, mul_le_mul_of_nonpos_right hx.1 hkR⟩

lemma inIv_divNat {x : ℝ} {a : Iv} (hx : inIv x a) {d : Nat} (hd : 0 < d) :
    inIv (x / (d : ℝ)) (ivDivNat a d) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hO := one_pos_R
  unfold inIv ivDivNat at *; dsimp only
  have hlo := divFloorNat_le a.1 hd
  have hhi := le_divCeilNat a.2 hd
  constructor
  · have h1 : ((divFloorNat a.1 d : Int) : ℝ) / (ONE : ℝ) ≤ (a.1 : ℝ) / ((ONE : ℝ) * (d : ℝ)) := by
      rw [div_le_div_iff₀ hO (mul_pos hO hdR)]; nlinarith
    have h2 : (a.1 : ℝ) / ((ONE : ℝ) * (d : ℝ)) ≤ x / (d : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hx.1 hdR.le
    exact h1.trans h2
  · have h1 : x / (d : ℝ) ≤ (a.2 : ℝ) / ((ONE : ℝ) * (d : ℝ)) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hx.2 hdR.le
    have h2 : (a.2 : ℝ) / ((ONE : ℝ) * (d : ℝ)) ≤ ((divCeilNat a.2 d : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hO hdR) hO]; nlinarith
    exact h1.trans h2

private lemma inIv_divRound {x : ℝ} {lo hi : Int}
    (hlo : (lo : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ x)
    (hhi : x ≤ (hi : ℝ) / ((ONE : ℝ) * (ONE : ℝ))) :
    inIv x (divFloor lo, divCeil hi) := by
  have hO := one_pos_R
  unfold inIv; dsimp only
  constructor
  · have h1 : ((divFloor lo : Int) : ℝ) / (ONE : ℝ) ≤ (lo : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
      rw [div_le_div_iff₀ hO (mul_pos hO hO)]
      nlinarith [divFloor_le lo]
    exact h1.trans hlo
  · have h2 : (hi : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) ≤ ((divCeil hi : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hO hO) hO]
      nlinarith [le_divCeil hi]
    exact hhi.trans h2

lemma inIv_mulPos {x y : ℝ} {a c : Iv} (hx : inIv x a) (hy : inIv y c) (hc : 0 ≤ c.1) :
    inIv (x * y) (ivMulPos a c) := by
  have hO := one_pos_R
  have hc1 : 0 ≤ (c.1 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast hc) hO.le
  have hy0 : 0 ≤ y := hc1.trans hy.1
  unfold ivMulPos; dsimp only
  apply inIv_divRound
  · split_ifs with ha
    · have ha1 : 0 ≤ (a.1 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast ha) hO.le
      have := mul_le_mul hx.1 hy.1 hc1 (ha1.trans hx.1)
      push_cast; rw [← div_mul_div_comm]; exact this
    · have ha1 : (a.1 : ℝ) / (ONE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge ha))) hO.le
      have h1 : (a.1 : ℝ) / (ONE : ℝ) * ((c.2 : ℝ) / (ONE : ℝ)) ≤ (a.1 : ℝ) / (ONE : ℝ) * y :=
        mul_le_mul_of_nonpos_left hy.2 ha1
      have h2 : (a.1 : ℝ) / (ONE : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx.1 hy0
      push_cast; rw [← div_mul_div_comm]; exact h1.trans h2
  · split_ifs with ha
    · have ha2 : 0 ≤ (a.2 : ℝ) / (ONE : ℝ) := div_nonneg (by exact_mod_cast ha) hO.le
      have h1 : x * y ≤ (a.2 : ℝ) / (ONE : ℝ) * y := mul_le_mul_of_nonneg_right hx.2 hy0
      have h2 : (a.2 : ℝ) / (ONE : ℝ) * y ≤ (a.2 : ℝ) / (ONE : ℝ) * ((c.2 : ℝ) / (ONE : ℝ)) :=
        mul_le_mul_of_nonneg_left hy.2 ha2
      push_cast; rw [← div_mul_div_comm]; exact h1.trans h2
    · have ha2 : (a.2 : ℝ) / (ONE : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge ha))) hO.le
      have h1 : x * y ≤ (a.2 : ℝ) / (ONE : ℝ) * y := mul_le_mul_of_nonneg_right hx.2 hy0
      have h2 : (a.2 : ℝ) / (ONE : ℝ) * y ≤ (a.2 : ℝ) / (ONE : ℝ) * ((c.1 : ℝ) / (ONE : ℝ)) :=
        mul_le_mul_of_nonpos_left hy.1 ha2
      push_cast; rw [← div_mul_div_comm]; exact h1.trans h2

lemma inIv_mul {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) :
    inIv (x * y) (ivMul a b) := by
  have hO := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hax1 : (a.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hax2 : x * (ONE : ℝ) ≤ (a.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hby1 : (b.1 : ℝ) ≤ y * (ONE : ℝ) := (div_le_iff₀ hO).mp hy.1
  have hby2 : y * (ONE : ℝ) ≤ (b.2 : ℝ) := (le_div_iff₀ hO).mp hy.2
  have hprod : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) = (x * y) * ((ONE : ℝ) * (ONE : ℝ)) := by ring
  unfold ivMul
  split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hby1, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb1]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb1]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb2]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb2]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (b.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge hb1)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1,
        show (0 : ℝ) < (b.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge hb2)]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb3]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb3]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb4]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb4]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (0 : ℝ) < (b.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge hb4)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2,
        show (b.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge hb3)]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb5,
        show (a.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge ha1)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (0 : ℝ) ≤ (b.1 : ℝ) by exact_mod_cast hb5,
        show (0 : ℝ) < (a.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge ha2)]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb6,
        show (0 : ℝ) < (a.2 : ℝ) by exact_mod_cast (Int.lt_of_not_ge ha2)]
    · rw [le_div_iff₀ hO2, ← hprod]; push_cast
      nlinarith only [hax1, hax2, hby1, hby2, show (b.2 : ℝ) ≤ 0 by exact_mod_cast hb6,
        show (a.1 : ℝ) < 0 by exact_mod_cast (Int.lt_of_not_ge ha1)]
  · dsimp only
    apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hprod]
      have hb1n : (b.1 : ℝ) < 0 := by exact_mod_cast (Int.lt_of_not_ge hb5)
      have hb2p : 0 < (b.2 : ℝ) := by exact_mod_cast (Int.lt_of_not_ge hb6)
      have h_all : min ((a.1 : ℝ) * (b.2 : ℝ)) ((a.2 : ℝ) * (b.1 : ℝ)) ≤
          (x * (ONE : ℝ)) * (y * (ONE : ℝ)) := by
        rcases le_total 0 (x * (ONE : ℝ)) with hx0 | hx0
        · exact (min_le_right _ _).trans (by nlinarith only [hx0, hax2, hby1, hb1n])
        · exact (min_le_left _ _).trans (by nlinarith only [hx0, hax1, hby2, hb2p])
      split_ifs with h12
      · push_cast
        have hle : (a.1 : ℝ) * (b.2 : ℝ) ≤ (a.2 : ℝ) * (b.1 : ℝ) := by exact_mod_cast h12
        rwa [min_eq_left hle] at h_all
      · push_cast
        have hle : (a.2 : ℝ) * (b.1 : ℝ) ≤ (a.1 : ℝ) * (b.2 : ℝ) := by
          exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h12))
        rwa [min_eq_right hle] at h_all
    · rw [le_div_iff₀ hO2, ← hprod]
      have ha2p : 0 < (a.2 : ℝ) := by exact_mod_cast (Int.lt_of_not_ge ha2)
      have hb2p : 0 < (b.2 : ℝ) := by exact_mod_cast (Int.lt_of_not_ge hb6)
      have h_all : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤
          max ((a.1 : ℝ) * (b.1 : ℝ)) ((a.2 : ℝ) * (b.2 : ℝ)) := by
        rcases le_total 0 (x * (ONE : ℝ)) with hx0 | hx0
        · rcases le_total 0 (y * (ONE : ℝ)) with hy0 | hy0
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
              nlinarith only [hx0, hy0, hax2, hby2]
            exact hle.trans (le_max_right _ _)
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
              nlinarith only [hx0, hy0, ha2p, hb2p]
            exact hle.trans (le_max_right _ _)
        · rcases le_total 0 (y * (ONE : ℝ)) with hy0 | hy0
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
              nlinarith only [hx0, hy0, ha2p, hb2p]
            exact hle.trans (le_max_right _ _)
          · have hle : (x * (ONE : ℝ)) * (y * (ONE : ℝ)) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by
              nlinarith only [hx0, hy0, hax1, hby1]
            exact hle.trans (le_max_left _ _)
      split_ifs with h34
      · push_cast
        have hle : (a.2 : ℝ) * (b.2 : ℝ) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by exact_mod_cast h34
        rwa [max_eq_left hle] at h_all
      · push_cast
        have hle : (a.1 : ℝ) * (b.1 : ℝ) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by
          exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge h34))
        rwa [max_eq_right hle] at h_all

lemma inIv_sq {x : ℝ} {a : Iv} (hx : inIv x a) : inIv (x ^ 2) (ivSq a) := by
  have hO := one_pos_R
  have hO2 : 0 < (ONE : ℝ) * (ONE : ℝ) := mul_pos hO hO
  have hax1 : (a.1 : ℝ) ≤ x * (ONE : ℝ) := (div_le_iff₀ hO).mp hx.1
  have hax2 : x * (ONE : ℝ) ≤ (a.2 : ℝ) := (le_div_iff₀ hO).mp hx.2
  have hsq : (x * (ONE : ℝ)) * (x * (ONE : ℝ)) = x ^ 2 * ((ONE : ℝ) * (ONE : ℝ)) := by ring
  unfold ivSq
  split_ifs with ha1 ha2 hm
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax1, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1]
    · rw [le_div_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax1, hax2, show (0 : ℝ) ≤ (a.1 : ℝ) by exact_mod_cast ha1]
  · apply inIv_divRound
    · rw [div_le_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2]
    · rw [le_div_iff₀ hO2, ← hsq]; push_cast
      nlinarith only [hax1, hax2, show (a.2 : ℝ) ≤ 0 by exact_mod_cast ha2]
  · dsimp only
    constructor
    · simp only [Int.cast_zero, zero_div]; positivity
    · have hma : (a.2 : ℝ) ≤ -(a.1 : ℝ) := by exact_mod_cast hm
      have h1 : x ^ 2 ≤ ((-a.1 * -a.1 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
        rw [le_div_iff₀ hO2, ← hsq]; push_cast; nlinarith only [hax1, hax2, hma]
      exact (inIv_divRound (x := x ^ 2) (lo := 0) (hi := -a.1 * -a.1)
        (by simp; positivity) h1).2
  · dsimp only
    constructor
    · simp only [Int.cast_zero, zero_div]; positivity
    · have hma : -(a.1 : ℝ) ≤ (a.2 : ℝ) := by
        exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hm))
      have h1 : x ^ 2 ≤ ((a.2 * a.2 : Int) : ℝ) / ((ONE : ℝ) * (ONE : ℝ)) := by
        rw [le_div_iff₀ hO2, ← hsq]; push_cast; nlinarith only [hax1, hax2, hma]
      exact (inIv_divRound (x := x ^ 2) (lo := 0) (hi := a.2 * a.2)
        (by simp; positivity) h1).2

lemma inIv_invPos {x : ℝ} {a : Iv} (hx : inIv x a) (ha : a.1 > 0) :
    inIv x⁻¹ (ivInvPos a) := by
  have hO := one_pos_R
  have ha1p : 0 < (a.1 : ℝ) := by exact_mod_cast ha
  have ha12 : a.1 ≤ a.2 := inIv_le hx
  have ha2p : 0 < (a.2 : ℝ) := by exact_mod_cast (Int.lt_of_lt_of_le ha ha12)
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos ha1p hO) hx.1
  have hal_eq : (a.1.natAbs : ℝ) = (a.1 : ℝ) := by
    have : (a.1.natAbs : Int) = a.1 := Int.natAbs_of_nonneg (Int.le_of_lt ha)
    rw [← Int.cast_natCast, this]
  have hah_eq : (a.2.natAbs : ℝ) = (a.2 : ℝ) := by
    have : (a.2.natAbs : Int) = a.2 := Int.natAbs_of_nonneg (Int.le_of_lt (Int.lt_of_lt_of_le ha ha12))
    rw [← Int.cast_natCast, this]
  have hal_pos : 0 < a.1.natAbs := Int.natAbs_pos.mpr (ne_of_gt ha)
  have hOsq : (ONE_SQ_NAT : ℝ) = (ONE : ℝ) * (ONE : ℝ) := by unfold ONE_SQ_NAT ONE; norm_num
  unfold ivInvPos; simp only [ha, ↓reduceIte]; unfold inIv; dsimp only
  constructor
  · have hdiv : (ONE_SQ_NAT / a.2.natAbs : ℕ) * a.2.natAbs ≤ ONE_SQ_NAT := Nat.div_mul_le_self _ _
    have hdivR : ((ONE_SQ_NAT / a.2.natAbs : ℕ) : ℝ) * (a.2 : ℝ) ≤ (ONE : ℝ) * (ONE : ℝ) := by
      rw [← hah_eq, ← hOsq]; exact_mod_cast hdiv
    have h1 : ((Int.ofNat (ONE_SQ_NAT / a.2.natAbs) : Int) : ℝ) / (ONE : ℝ) ≤ (ONE : ℝ) / (a.2 : ℝ) := by
      rw [div_le_div_iff₀ hO ha2p, Int.ofNat_eq_natCast, Int.cast_natCast]; exact hdivR
    have h2 : (ONE : ℝ) / (a.2 : ℝ) ≤ x⁻¹ := by
      rw [← inv_div]; exact inv_anti₀ hxpos hx.2
    exact h1.trans h2
  · have hdiv : ONE_SQ_NAT ≤ ((ONE_SQ_NAT + a.1.natAbs - 1) / a.1.natAbs) * a.1.natAbs := by
      have hlt := Nat.lt_div_mul_add (a := ONE_SQ_NAT + a.1.natAbs - 1) hal_pos
      omega
    have hdivR : (ONE : ℝ) * (ONE : ℝ) ≤ (((ONE_SQ_NAT + a.1.natAbs - 1) / a.1.natAbs : ℕ) : ℝ) * (a.1 : ℝ) := by
      rw [← hal_eq, ← hOsq]; exact_mod_cast hdiv
    have h1 : x⁻¹ ≤ (ONE : ℝ) / (a.1 : ℝ) := by
      rw [← inv_div]; exact inv_anti₀ (div_pos ha1p hO) hx.1
    have h2 : (ONE : ℝ) / (a.1 : ℝ) ≤ ((Int.ofNat ((ONE_SQ_NAT + a.1.natAbs - 1) / a.1.natAbs) : Int) : ℝ) / (ONE : ℝ) := by
      rw [div_le_div_iff₀ ha1p hO, Int.ofNat_eq_natCast, Int.cast_natCast]; exact hdivR
    exact h1.trans h2

lemma inIv_inv {x : ℝ} {a : Iv} (hx : inIv x a) (hne : a.1 > 0 ∨ a.2 < 0) :
    inIv x⁻¹ (ivInv a) := by
  unfold ivInv
  rcases hne with hpos | hneg
  · simp only [hpos, ↓reduceIte]; exact inIv_invPos hx hpos
  · have hnot : ¬ (a.1 > 0) := by
      have h12 := inIv_le hx; omega
    simp only [hnot, hneg, ↓reduceIte]
    have hnx := inIv_neg hx
    have hnpos : (ivNeg a).1 > 0 := by unfold ivNeg; omega
    have hinv := inIv_invPos hnx hnpos
    have := inIv_neg hinv
    simpa [inv_neg] using this

lemma inIv_div {x y : ℝ} {a b : Iv} (hx : inIv x a) (hy : inIv y b) (hne : b.1 > 0 ∨ b.2 < 0) :
    inIv (x / y) (ivDiv a b) := by
  rw [div_eq_mul_inv]
  exact inIv_mul hx (inIv_inv hy hne)

lemma inIv_sqrt {x : ℝ} {a : Iv} (hx : inIv x a) (ha : a.1 ≥ 0) :
    inIv (Real.sqrt x) (ivSqrt a) := by
  have hO := one_pos_R
  have ha12 : a.1 ≤ a.2 := inIv_le hx
  have ha2_nn : 0 ≤ a.2 := Int.le_trans ha ha12
  have hal_eq : (a.1.natAbs : ℝ) = (a.1 : ℝ) := by
    have : (a.1.natAbs : Int) = a.1 := Int.natAbs_of_nonneg ha
    rw [← Int.cast_natCast, this]
  have hah_eq : (a.2.natAbs : ℝ) = (a.2 : ℝ) := by
    have : (a.2.natAbs : Int) = a.2 := Int.natAbs_of_nonneg ha2_nn
    rw [← Int.cast_natCast, this]
  have hON : (ONE_NAT : ℝ) = (ONE : ℝ) := by unfold ONE_NAT ONE; norm_num
  unfold ivSqrt; simp only [ha, ↓reduceIte]; unfold inIv; dsimp only
  constructor
  · set nlo := a.1.natAbs * ONE_NAT
    set r0 := isqrtNewton nlo
    set rlo := if r0 * r0 ≤ nlo then r0 else 0
    have hsq : rlo ^ 2 ≤ nlo := by
      dsimp only [rlo]; split_ifs with h
      · rw [sq]; exact h
      · simp
    have hsqR : (rlo : ℝ) ^ 2 ≤ (a.1 : ℝ) * (ONE : ℝ) := by
      rw [← hal_eq, ← hON]; exact_mod_cast hsq
    have h1 : (((Int.ofNat rlo : Int) : ℝ) / (ONE : ℝ)) ^ 2 ≤ x := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, div_pow]
      calc (rlo : ℝ) ^ 2 / (ONE : ℝ) ^ 2
          ≤ ((a.1 : ℝ) * (ONE : ℝ)) / (ONE : ℝ) ^ 2 := div_le_div_of_nonneg_right hsqR (by positivity)
        _ = (a.1 : ℝ) / (ONE : ℝ) := by field_simp [hO.ne']
        _ ≤ x := hx.1
    have h2 := Real.sqrt_le_sqrt h1
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h2 ⊢
    rwa [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hO.le)] at h2
  · set nhi := a.2.natAbs * ONE_NAT
    set r1 := isqrtNewton nhi
    set rhi := if nhi ≤ r1 * r1 then r1 else if nhi ≤ (r1 + 1) * (r1 + 1) then r1 + 1 else nhi + 1
    have hge : nhi ≤ rhi ^ 2 := by
      dsimp only [rhi]; split_ifs with h1 h2
      · rw [sq]; exact h1
      · rw [sq]; exact h2
      · rw [sq]; nlinarith
    have hgeR : (a.2 : ℝ) * (ONE : ℝ) ≤ (rhi : ℝ) ^ 2 := by
      rw [← hah_eq, ← hON]; exact_mod_cast hge
    have h1 : x ≤ (((Int.ofNat rhi : Int) : ℝ) / (ONE : ℝ)) ^ 2 := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, div_pow]
      calc x ≤ (a.2 : ℝ) / (ONE : ℝ) := hx.2
        _ = ((a.2 : ℝ) * (ONE : ℝ)) / (ONE : ℝ) ^ 2 := by field_simp [hO.ne']
        _ ≤ ((rhi : ℝ) ^ 2) / (ONE : ℝ) ^ 2 := div_le_div_of_nonneg_right hgeR (by positivity)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h2 ⊢
    rwa [Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hO.le)] at h2


lemma pi_in_PI_IV : inIv Real.pi PI_IV := by
  unfold inIv PI_IV ONE; dsimp only; push_cast
  have h1 : (55267482437722 : ℝ) / 17592186044416 ≤ 3.14159265358979323846 := by norm_num
  have h2 : (3.14159265358979323847 : ℝ) ≤ 55267482437723 / 17592186044416 := by norm_num
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20, h1, h2]

lemma two_pi_in_TWO_PI_IV : inIv (2 * Real.pi) TWO_PI_IV := by
  unfold inIv TWO_PI_IV ONE; dsimp only; push_cast
  have h1 : (110534964875444 : ℝ) / 17592186044416 ≤ 2 * 3.14159265358979323846 := by norm_num
  have h2 : (2 * 3.14159265358979323847 : ℝ) ≤ 110534964875445 / 17592186044416 := by norm_num
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20, h1, h2]

lemma half_pi_in_HALF_PI_IV : inIv (Real.pi / 2) HALF_PI_IV := by
  unfold inIv HALF_PI_IV ONE; dsimp only; push_cast
  have h1 : (27633741218861 : ℝ) / 17592186044416 ≤ 3.14159265358979323846 / 2 := by norm_num
  have h2 : (3.14159265358979323847 / 2 : ℝ) ≤ 27633741218862 / 17592186044416 := by norm_num
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20, h1, h2]

lemma sqrt3_in_S3_IV : inIv (Real.sqrt 3) S3_IV := by
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold inIv S3_IV ONE; dsimp only; push_cast
  have h1 : ((30470560045132 : ℝ) / 17592186044416) ^ 2 ≤ 3 := by norm_num
  have h2 : (3 : ℝ) ≤ ((30470560045133 : ℝ) / 17592186044416) ^ 2 := by norm_num
  constructor
  · nlinarith only [hs3_nn, hs3_sq, h1]
  · nlinarith only [hs3_nn, hs3_sq, h2]

lemma sqrt3_half_in_S3H_IV : inIv (Real.sqrt 3 / 2) S3H_IV := by
  have h := sqrt3_in_S3_IV
  unfold inIv S3_IV S3H_IV ONE at *; dsimp only at *; push_cast at *
  constructor <;> linarith

lemma inv_sqrt3_in_INV_S3_IV : inIv (1 / Real.sqrt 3) INV_S3_IV := by
  have h := sqrt3_in_S3_IV
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold inIv S3_IV INV_S3_IV ONE at *; dsimp only at *; push_cast at *
  have h1 : (10156853348377 : ℝ) / 17592186044416 * (30470560045133 / 17592186044416) ≤ 1 := by norm_num
  have h2 : (1 : ℝ) ≤ (10156853348378 : ℝ) / 17592186044416 * (30470560045132 / 17592186044416) := by norm_num
  constructor
  · rw [le_div_iff₀ hs3_pos]; nlinarith only [h.2, hs3_pos, h1]
  · rw [div_le_iff₀ hs3_pos]; nlinarith only [h.1, hs3_pos, h2]

noncomputable def sigmaRad : ℝ := (7747 : ℝ) / 5000 * (Real.pi / 180)

lemma sigmaRad_in_SIGMA_IV : inIv sigmaRad SIGMA_IV := by
  have heq : sigmaRad = (Real.pi * ((7747 : Int) : ℝ)) / ((900000 : Nat) : ℝ) := by
    unfold sigmaRad; push_cast; ring
  rw [heq]
  exact inIv_divNat (inIv_scaleInt pi_in_PI_IV 7747) (by decide)

noncomputable def nStar : Plane := ⟨(-12201 : ℝ) / 32201, (29800 : ℝ) / 32201⟩
noncomputable def uAlong : Plane := ⟨(29800 : ℝ) / 32201, (12201 : ℝ) / 32201⟩
noncomputable def cStar : ℝ := (104381 : ℝ) / 200000

lemma norm_nStar : ‖nStar‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]; unfold nStar; norm_num

lemma nStar_in_NSTAR_IV : inVec2 nStar NSTAR_IV :=
  ⟨by simpa [nStar, NSTAR_IV, NSTAR_X_IV] using inIv_rat (-12201) (by decide : 0 < 32201),
   by simpa [nStar, NSTAR_IV, NSTAR_Y_IV] using inIv_rat 29800 (by decide : 0 < 32201)⟩

lemma uAlong_in_UALONG_IV : inVec2 uAlong UALONG_IV :=
  ⟨by simpa [uAlong, UALONG_IV, NSTAR_Y_IV] using inIv_rat 29800 (by decide : 0 < 32201),
   by have h := inIv_neg (inIv_rat (-12201) (by decide : 0 < 32201))
      have heq : -(((-12201 : Int) : ℝ) / ((32201 : Nat) : ℝ)) = (12201 : ℝ) / 32201 := by
        push_cast; ring
      rw [heq] at h
      exact h⟩

lemma cStar_in_CSTAR_IV : inIv cStar CSTAR_IV := by
  simpa [cStar, CSTAR_IV] using inIv_rat 104381 (by decide : 0 < 200000)


private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ : ℝ => (0 : ℝ)) (f' := fun _ => 0)
    (B := f) (B' := f') continuousOn_const
    (fun t _ => (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    hf0.ge (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t ht => hnn t ht.1) ⟨hx, le_rfl⟩

private lemma hasDerivAt_pow_succ_aux (k : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
  induction k with
  | zero => simpa using hasDerivAt_id' t
  | succ k ih =>
    have hmul := ih.fun_mul (hasDerivAt_id' t)
    convert hmul using 1
    · funext y; rw [pow_succ]
    · push_cast; ring

private lemma hasDerivAt_pow_div_fact (k : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ)) (t ^ k / (k.factorial : ℝ)) t := by
  have hp := hasDerivAt_pow_succ_aux k t
  have h2 := hp.div_const ((k + 1).factorial : ℝ)
  convert h2 using 1
  have hf : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [hf]; field_simp [hk1, hkf]

private noncomputable def cosSum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (x ^ (2 * k) / ((2 * k).factorial : ℝ))

private noncomputable def sinSum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))

private lemma hasDerivAt_sinSum (m : ℕ) (t : ℝ) :
    HasDerivAt (sinSum m) (cosSum m t) t := by
  unfold sinSum cosSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  simpa using (hasDerivAt_pow_div_fact (2 * k) t).const_mul ((-1 : ℝ) ^ k)

private lemma hasDerivAt_cosSum_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (cosSum (m + 1)) (-sinSum m t) t := by
  have hsplit : ∀ y : ℝ, cosSum (m + 1) y =
      1 + ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (y ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) := by
    intro y; unfold cosSum; rw [Finset.sum_range_succ', add_comm]; simp [Nat.mul_add]
  have heq : cosSum (m + 1) = fun y =>
      1 + ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (y ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)) :=
    funext hsplit
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ => 1 + ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ (k + 1) * (y ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)))
      (0 + ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) t := by
    refine (hasDerivAt_const t (1 : ℝ)).add (HasDerivAt.fun_sum fun k _ => ?_)
    have h1 := hasDerivAt_pow_div_fact (2 * k + 1) t
    simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega] using h1.const_mul ((-1 : ℝ) ^ (k + 1))
  convert hd using 1
  unfold sinSum
  rw [zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]; ring

private lemma cosSum_zero_val (m : ℕ) : cosSum (m + 1) 0 = 1 := by
  unfold cosSum
  rw [Finset.sum_range_succ']
  simp

private lemma sinSum_zero_val (m : ℕ) : sinSum m 0 = 0 := by
  unfold sinSum
  apply Finset.sum_eq_zero; intro k _
  simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]

private lemma cos_sin_alternating_bounds :
    ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      Real.cos x ≤ cosSum (2 * n + 1) x ∧
      Real.sin x ≤ sinSum (2 * n + 1) x ∧
      cosSum (2 * n + 2) x ≤ Real.cos x ∧
      sinSum (2 * n + 2) x ≤ Real.sin x := by
  have step_c_to_s : ∀ m : ℕ,
      (∀ t, 0 ≤ t → Real.cos t ≤ cosSum m t) →
      (∀ x, 0 ≤ x → Real.sin x ≤ sinSum m x) := by
    intro m hc x hx
    have h := nonneg_of_deriv_nonneg (f := fun t => sinSum m t - Real.sin t)
      (f' := fun t => cosSum m t - Real.cos t)
      (by simp [sinSum_zero_val])
      (fun t => (hasDerivAt_sinSum m t).sub (Real.hasDerivAt_sin t))
      (fun t ht => sub_nonneg.mpr (hc t ht)) x hx
    linarith
  have step_s_to_c : ∀ m : ℕ,
      (∀ t, 0 ≤ t → Real.sin t ≤ sinSum m t) →
      (∀ x, 0 ≤ x → cosSum (m + 1) x ≤ Real.cos x) := by
    intro m hs x hx
    have h := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - cosSum (m + 1) t)
      (f' := fun t => sinSum m t - Real.sin t)
      (by simp [cosSum_zero_val])
      (fun t => by
        have h1 := (Real.hasDerivAt_cos t).fun_sub (hasDerivAt_cosSum_succ m t)
        convert h1 using 1; ring)
      (fun t ht => sub_nonneg.mpr (hs t ht)) x hx
    linarith
  have step_c_to_s_lo : ∀ m : ℕ,
      (∀ t, 0 ≤ t → cosSum m t ≤ Real.cos t) →
      (∀ x, 0 ≤ x → sinSum m x ≤ Real.sin x) := by
    intro m hc x hx
    have h := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - sinSum m t)
      (f' := fun t => Real.cos t - cosSum m t)
      (by simp [sinSum_zero_val])
      (fun t => (Real.hasDerivAt_sin t).fun_sub (hasDerivAt_sinSum m t))
      (fun t ht => sub_nonneg.mpr (hc t ht)) x hx
    linarith
  have step_s_to_c_hi : ∀ m : ℕ,
      (∀ t, 0 ≤ t → sinSum m t ≤ Real.sin t) →
      (∀ x, 0 ≤ x → Real.cos x ≤ cosSum (m + 1) x) := by
    intro m hs x hx
    have h := nonneg_of_deriv_nonneg (f := fun t => cosSum (m + 1) t - Real.cos t)
      (f' := fun t => Real.sin t - sinSum m t)
      (by simp [cosSum_zero_val])
      (fun t => by
        have h1 := (hasDerivAt_cosSum_succ m t).fun_sub (Real.hasDerivAt_cos t)
        convert h1 using 1; ring)
      (fun t ht => sub_nonneg.mpr (hs t ht)) x hx
    linarith
  have hall : ∀ n : ℕ, (∀ x, 0 ≤ x → Real.cos x ≤ cosSum (2 * n + 1) x) ∧
      (∀ x, 0 ≤ x → Real.sin x ≤ sinSum (2 * n + 1) x) ∧
      (∀ x, 0 ≤ x → cosSum (2 * n + 2) x ≤ Real.cos x) ∧
      (∀ x, 0 ≤ x → sinSum (2 * n + 2) x ≤ Real.sin x) := by
    intro n
    induction n with
    | zero =>
      have hc1 : ∀ x, 0 ≤ x → Real.cos x ≤ cosSum 1 x := fun x _ => by
        have : cosSum 1 x = 1 := by unfold cosSum; simp
        rw [this]; exact Real.cos_le_one x
      have hs1 := step_c_to_s 1 hc1
      have hc2 := step_s_to_c 1 hs1
      have hs2 := step_c_to_s_lo 2 hc2
      exact ⟨hc1, hs1, hc2, hs2⟩
    | succ n ih =>
      have hc1 : ∀ x, 0 ≤ x → Real.cos x ≤ cosSum (2 * (n + 1) + 1) x :=
        step_s_to_c_hi (2 * n + 2) ih.2.2.2
      have hs1 := step_c_to_s (2 * (n + 1) + 1) hc1
      have hc2 := step_s_to_c (2 * (n + 1) + 1) hs1
      have hs2 := step_c_to_s_lo (2 * (n + 1) + 2) hc2
      exact ⟨hc1, hs1, hc2, hs2⟩
  intro n x hx
  exact ⟨(hall n).1 x hx, (hall n).2.1 x hx, (hall n).2.2.1 x hx, (hall n).2.2.2 x hx⟩

private noncomputable def sinHorner (x : ℝ) : ℝ :=
  let x2 := x ^ 2
  x * (1 - (1 - (1 - (1 - (1 - (1 - x2 / 156) * (x2 / 110)) * (x2 / 72)) *
    (x2 / 42)) * (x2 / 20)) * (x2 / 6))

private noncomputable def cosHorner (x : ℝ) : ℝ :=
  let x2 := x ^ 2
  1 - (1 - (1 - (1 - (1 - (1 - x2 / 132) * (x2 / 90)) * (x2 / 56)) *
    (x2 / 30)) * (x2 / 12)) * (x2 / 2)

private lemma sinHorner_eq_sinSum7 (x : ℝ) : sinHorner x = sinSum 7 x := by
  unfold sinHorner sinSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  ring

private lemma cosHorner_eq_cosSum7 (x : ℝ) : cosHorner x = cosSum 7 x := by
  unfold cosHorner cosSum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  ring

private lemma abs_sin_sub_sinHorner (x : ℝ) (hx : |x| ≤ 84 / 100) :
    |Real.sin x - sinHorner x| ≤ 2 / (ONE : ℝ) := by
  have hbound : |x| ^ 15 / ((15 : ℕ).factorial : ℝ) ≤ 2 / (ONE : ℝ) := by
    have hpow : |x| ^ 15 ≤ (84 / 100 : ℝ) ^ 15 := pow_le_pow_left₀ (abs_nonneg x) hx 15
    have hnum : (84 / 100 : ℝ) ^ 15 / ((15 : ℕ).factorial : ℝ) ≤ 2 / (ONE : ℝ) := by
      unfold ONE; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans hnum
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y - sinSum 7 y| ≤ y ^ 15 / ((15 : ℕ).factorial : ℝ) := by
    intro y hy
    have hb := cos_sin_alternating_bounds 3 y hy
    have hhi : Real.sin y ≤ sinSum 7 y := hb.2.1
    have hlo : sinSum 8 y ≤ Real.sin y := hb.2.2.2
    have hdiff : sinSum 7 y - sinSum 8 y = y ^ 15 / ((15 : ℕ).factorial : ℝ) := by
      unfold sinSum
      rw [Finset.sum_range_succ _ 7]
      norm_num
    rw [abs_le]; constructor <;> linarith
  rw [sinHorner_eq_sinSum7]
  rcases le_total 0 x with hxp | hxn
  · rw [abs_of_nonneg hxp] at hbound; exact (hnonneg x hxp).trans hbound
  · have hnx : 0 ≤ -x := by linarith
    have hodd : sinSum 7 (-x) = -sinSum 7 x := by
      unfold sinSum; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring
    have heq : |Real.sin x - sinSum 7 x| = |Real.sin (-x) - sinSum 7 (-x)| := by
      rw [Real.sin_neg, hodd, show -Real.sin x - -sinSum 7 x = -(Real.sin x - sinSum 7 x) by ring, abs_neg]
    rw [heq]; rw [abs_of_nonpos hxn] at hbound
    exact (hnonneg (-x) hnx).trans hbound

private lemma abs_cos_sub_cosHorner (x : ℝ) (hx : |x| ≤ 84 / 100) :
    |Real.cos x - cosHorner x| ≤ 20 / (ONE : ℝ) := by
  have hbound : |x| ^ 14 / ((14 : ℕ).factorial : ℝ) ≤ 20 / (ONE : ℝ) := by
    have hpow : |x| ^ 14 ≤ (84 / 100 : ℝ) ^ 14 := pow_le_pow_left₀ (abs_nonneg x) hx 14
    have hnum : (84 / 100 : ℝ) ^ 14 / ((14 : ℕ).factorial : ℝ) ≤ 20 / (ONE : ℝ) := by
      unfold ONE; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans hnum
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.cos y - cosSum 7 y| ≤ y ^ 14 / ((14 : ℕ).factorial : ℝ) := by
    intro y hy
    have hb := cos_sin_alternating_bounds 3 y hy
    have hhi : Real.cos y ≤ cosSum 7 y := hb.1
    have hlo : cosSum 8 y ≤ Real.cos y := hb.2.2.1
    have hdiff : cosSum 7 y - cosSum 8 y = y ^ 14 / ((14 : ℕ).factorial : ℝ) := by
      unfold cosSum
      rw [Finset.sum_range_succ _ 7]
      norm_num
    rw [abs_le]; constructor <;> linarith
  rw [cosHorner_eq_cosSum7]
  rcases le_total 0 x with hxp | hxn
  · rw [abs_of_nonneg hxp] at hbound; exact (hnonneg x hxp).trans hbound
  · have hnx : 0 ≤ -x := by linarith
    have heven : cosSum 7 (-x) = cosSum 7 x := by
      unfold cosSum
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [← Real.cos_neg x, ← heven]; rw [abs_of_nonpos hxn] at hbound
    exact (hnonneg (-x) hnx).trans hbound

private lemma inIv_divNat_nonneg {a : Iv} (ha : 0 ≤ a.1) (d : Nat) : 0 ≤ (ivDivNat a d).1 := by
  unfold ivDivNat divFloorNat
  cases h : a.1 with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n => omega

private lemma inIv_sq_nonneg (a : Iv) : 0 ≤ (ivSq a).1 := by
  unfold ivSq
  split_ifs with h1 h2 hm
  · have hnn : 0 ≤ a.1 * a.1 := Int.mul_nonneg h1 h1
    unfold divFloor divFloorNat
    cases h : a.1 * a.1 with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => omega
  · have hnn : 0 ≤ a.2 * a.2 := Int.mul_nonneg_of_nonpos_of_nonpos h2 h2
    unfold divFloor divFloorNat
    cases h : a.2 * a.2 with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => omega
  · exact le_rfl
  · exact le_rfl

lemma inIv_sinSmall {x : ℝ} {a : Iv} (hx : inIv x a) (hab : |x| ≤ 84 / 100) :
    inIv (Real.sin x) (ivSinSmall a) := by
  have hx2 : inIv (x ^ 2) (ivSq a) := inIv_sq hx
  have hx2_nn : 0 ≤ (ivSq a).1 := inIv_sq_nonneg a
  have ht6 := inIv_sub inIv_one (inIv_divNat hx2 (by decide : 0 < 156))
  have ht5 := inIv_sub inIv_one (inIv_mulPos ht6 (inIv_divNat hx2 (by decide : 0 < 110))
    (inIv_divNat_nonneg hx2_nn 110))
  have ht4 := inIv_sub inIv_one (inIv_mulPos ht5 (inIv_divNat hx2 (by decide : 0 < 72))
    (inIv_divNat_nonneg hx2_nn 72))
  have ht3 := inIv_sub inIv_one (inIv_mulPos ht4 (inIv_divNat hx2 (by decide : 0 < 42))
    (inIv_divNat_nonneg hx2_nn 42))
  have ht2 := inIv_sub inIv_one (inIv_mulPos ht3 (inIv_divNat hx2 (by decide : 0 < 20))
    (inIv_divNat_nonneg hx2_nn 20))
  have ht1 := inIv_sub inIv_one (inIv_mulPos ht2 (inIv_divNat hx2 (by decide : 0 < 6))
    (inIv_divNat_nonneg hx2_nn 6))
  have hs := inIv_mul hx ht1
  have hsh : x * (1 - (1 - (1 - (1 - (1 - (1 - x ^ 2 / (156 : ℕ)) * (x ^ 2 / (110 : ℕ))) *
      (x ^ 2 / (72 : ℕ))) * (x ^ 2 / (42 : ℕ))) * (x ^ 2 / (20 : ℕ))) * (x ^ 2 / (6 : ℕ))) =
      sinHorner x := by unfold sinHorner; norm_num
  rw [hsh] at hs
  have herr := abs_le.mp (abs_sin_sub_sinHorner x hab)
  unfold ivSinSmall
  unfold inIv at hs ⊢
  dsimp only at hs ⊢
  push_cast
  constructor
  · rw [sub_div]; linarith only [hs.1, herr.1]
  · rw [add_div]; linarith only [hs.2, herr.2]

lemma inIv_cosSmall {x : ℝ} {a : Iv} (hx : inIv x a) (hab : |x| ≤ 84 / 100) :
    inIv (Real.cos x) (ivCosSmall a) := by
  have hx2 : inIv (x ^ 2) (ivSq a) := inIv_sq hx
  have hx2_nn : 0 ≤ (ivSq a).1 := inIv_sq_nonneg a
  have ht5 := inIv_sub inIv_one (inIv_divNat hx2 (by decide : 0 < 132))
  have ht4 := inIv_sub inIv_one (inIv_mulPos ht5 (inIv_divNat hx2 (by decide : 0 < 90))
    (inIv_divNat_nonneg hx2_nn 90))
  have ht3 := inIv_sub inIv_one (inIv_mulPos ht4 (inIv_divNat hx2 (by decide : 0 < 56))
    (inIv_divNat_nonneg hx2_nn 56))
  have ht2 := inIv_sub inIv_one (inIv_mulPos ht3 (inIv_divNat hx2 (by decide : 0 < 30))
    (inIv_divNat_nonneg hx2_nn 30))
  have ht1 := inIv_sub inIv_one (inIv_mulPos ht2 (inIv_divNat hx2 (by decide : 0 < 12))
    (inIv_divNat_nonneg hx2_nn 12))
  have hc := inIv_sub inIv_one (inIv_mulPos ht1 (inIv_divNat hx2 (by decide : 0 < 2))
    (inIv_divNat_nonneg hx2_nn 2))
  have hch : 1 - (1 - (1 - (1 - (1 - (1 - x ^ 2 / (132 : ℕ)) * (x ^ 2 / (90 : ℕ))) *
      (x ^ 2 / (56 : ℕ))) * (x ^ 2 / (30 : ℕ))) * (x ^ 2 / (12 : ℕ))) * (x ^ 2 / (2 : ℕ)) =
      cosHorner x := by unfold cosHorner; norm_num
  rw [hch] at hc
  have herr := abs_le.mp (abs_cos_sub_cosHorner x hab)
  unfold ivCosSmall
  unfold inIv at hc ⊢
  dsimp only at hc ⊢
  push_cast
  constructor
  · rw [sub_div]; linarith only [hc.1, herr.1]
  · rw [add_div]; linarith only [hc.2, herr.2]

lemma abs_le_ivAbsHi {x : ℝ} {a : Iv} (hx : inIv x a) :
    |x| ≤ (ivAbsHi a : ℝ) / (ONE : ℝ) := by
  have hO := one_pos_R
  have h1 : |x| ≤ max (|(a.1 : ℝ)| / (ONE : ℝ)) (|(a.2 : ℝ)| / (ONE : ℝ)) := by
    rw [abs_le]
    constructor
    · have ha1 : -( |(a.1 : ℝ)| / (ONE : ℝ) ) ≤ (a.1 : ℝ) / (ONE : ℝ) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hO.le
      linarith [hx.1, le_max_left (|(a.1 : ℝ)| / (ONE : ℝ)) (|(a.2 : ℝ)| / (ONE : ℝ))]
    · have ha2 : (a.2 : ℝ) / (ONE : ℝ) ≤ |(a.2 : ℝ)| / (ONE : ℝ) :=
        div_le_div_of_nonneg_right (le_abs_self _) hO.le
      linarith [hx.2, le_max_right (|(a.1 : ℝ)| / (ONE : ℝ)) (|(a.2 : ℝ)| / (ONE : ℝ))]
  set u : Int := if a.1 < 0 then -a.1 else a.1
  set v : Int := if a.2 < 0 then -a.2 else a.2
  have hu : (u : ℝ) = |(a.1 : ℝ)| := by
    dsimp only [u]; split_ifs with h
    · push_cast; rw [abs_of_neg (by exact_mod_cast h)]
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ a.1 by omega))]
  have hv : (v : ℝ) = |(a.2 : ℝ)| := by
    dsimp only [v]; split_ifs with h
    · push_cast; rw [abs_of_neg (by exact_mod_cast h)]
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ a.2 by omega))]
  have hdef : ivAbsHi a = if u ≥ v then u else v := rfl
  rw [hdef]
  refine h1.trans ?_
  split_ifs with huv
  · have hge : |(a.2 : ℝ)| ≤ |(a.1 : ℝ)| := by rw [← hu, ← hv]; exact_mod_cast huv
    rw [hu, max_eq_left (div_le_div_of_nonneg_right hge hO.le)]
  · have hlt : |(a.1 : ℝ)| ≤ |(a.2 : ℝ)| := by
      rw [← hu, ← hv]; exact_mod_cast (show u ≤ v by omega)
    rw [hv, max_eq_right (div_le_div_of_nonneg_right hlt hO.le)]

lemma inIv_cosSinQuad {θ : ℝ} {a : Iv} {q : Int} (hθ : inIv θ a)
    (hok : (ivCosSinQuad a q).2 = true) :
    inIv (Real.cos θ) (ivCosSinQuad a q).1.1 ∧ inIv (Real.sin θ) (ivCosSinQuad a q).1.2 := by
  set rIv := ivSub a (ivScaleInt HALF_PI_IV q)
  have hguard : ¬ (ivAbsHi rIv > 14700000000000) := by
    intro hgt
    unfold ivCosSinQuad at hok
    simp only [rIv, hgt, ↓reduceIte] at hok
    cases hok
  have hr_le : ivAbsHi rIv ≤ 14700000000000 := by omega
  set r := θ - (Real.pi / 2) * (q : ℝ)
  have hr_in : inIv r rIv := inIv_sub hθ (inIv_scaleInt half_pi_in_HALF_PI_IV q)
  have hr_abs : |r| ≤ 84 / 100 := by
    have h1 := abs_le_ivAbsHi hr_in
    have h2 : (ivAbsHi rIv : ℝ) ≤ 14700000000000 := by exact_mod_cast hr_le
    have h3 : (14700000000000 : ℝ) / (ONE : ℝ) ≤ 84 / 100 := by unfold ONE; norm_num
    exact h1.trans ((div_le_div_of_nonneg_right h2 one_pos_R.le).trans h3)
  have hc := inIv_cosSmall hr_in hr_abs
  have hs := inIv_sinSmall hr_in hr_abs
  set k : Int := q / 4
  set m : Int := q % 4
  have hm_nn : 0 ≤ m := Int.emod_nonneg q (by decide)
  have hm_lt : m < 4 := Int.emod_lt_of_pos q (by decide)
  have hqm : q = 4 * k + m := by dsimp only [k, m]; omega
  have hθ_eq : θ = (r + (m : ℝ) * (Real.pi / 2)) + (k : ℝ) * (2 * Real.pi) := by
    have hqmR : (q : ℝ) = 4 * (k : ℝ) + (m : ℝ) := by exact_mod_cast hqm
    dsimp only [r]; rw [hqmR]; ring
  have hcos_k : Real.cos θ = Real.cos (r + (m : ℝ) * (Real.pi / 2)) := by
    rw [hθ_eq, Real.cos_add_int_mul_two_pi]
  have hsin_k : Real.sin θ = Real.sin (r + (m : ℝ) * (Real.pi / 2)) := by
    rw [hθ_eq, Real.sin_add_int_mul_two_pi]
  unfold ivCosSinQuad
  simp only [rIv, hguard, ↓reduceIte]
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with hm0 | hm1 | hm2 | hm3
  · have hbe : (q % 4 == 0) = true := by simp [m, hm0]
    simp only [hbe, ↓reduceIte]
    rw [hcos_k, hsin_k, hm0]; simpa using And.intro hc hs
  · have hb0 : (q % 4 == 0) = false := by
      change (m == 0) = false; rw [hm1]; decide
    have hb1 : (q % 4 == 1) = true := by
      change (m == 1) = true; rw [hm1]; decide
    simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte]
    rw [hcos_k, hsin_k, hm1]
    simpa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using And.intro (inIv_neg hs) hc
  · have hb0 : (q % 4 == 0) = false := by change (m == 0) = false; rw [hm2]; decide
    have hb1 : (q % 4 == 1) = false := by change (m == 1) = false; rw [hm2]; decide
    have hb2 : (q % 4 == 2) = true := by change (m == 2) = true; rw [hm2]; decide
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    rw [hcos_k, hsin_k, hm2]
    have h2 : r + ((2 : Int) : ℝ) * (Real.pi / 2) = r + Real.pi := by push_cast; ring
    rw [h2, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨inIv_neg hc, inIv_neg hs⟩
  · have hb0 : (q % 4 == 0) = false := by change (m == 0) = false; rw [hm3]; decide
    have hb1 : (q % 4 == 1) = false := by change (m == 1) = false; rw [hm3]; decide
    have hb2 : (q % 4 == 2) = false := by change (m == 2) = false; rw [hm3]; decide
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    rw [hcos_k, hsin_k, hm3]
    have h3 : r + ((3 : Int) : ℝ) * (Real.pi / 2) = (r - Real.pi / 2) + (1 : Int) * (2 * Real.pi) := by
      push_cast; ring
    rw [h3, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    exact ⟨hs, inIv_neg hc⟩

lemma inIv_cosSin {θ : ℝ} {a : Iv} (hθ : inIv θ a) (hok : (ivCosSin a).2 = true) :
    inIv (Real.cos θ) (ivCosSin a).1.1 ∧ inIv (Real.sin θ) (ivCosSin a).1.2 :=
  inIv_cosSinQuad hθ hok

lemma inIv_cosSinDeg (degNum : Int) {degDen : Nat} (hd : 0 < degDen)
    (hok : (ivCosSinDeg degNum degDen).2 = true) :
    inIv (Real.cos (((degNum : ℝ) / (degDen : ℝ)) * (Real.pi / 180))) (ivCosSinDeg degNum degDen).1.1 ∧
    inIv (Real.sin (((degNum : ℝ) / (degDen : ℝ)) * (Real.pi / 180))) (ivCosSinDeg degNum degDen).1.2 := by
  have hrad : ((degNum : ℝ) / (degDen : ℝ)) * (Real.pi / 180) =
      (Real.pi * (degNum : ℝ)) / ((180 * degDen : Nat) : ℝ) := by
    push_cast; ring
  rw [hrad]
  have hin : inIv ((Real.pi * (degNum : ℝ)) / ((180 * degDen : Nat) : ℝ))
      (ivDivNat (ivScaleInt PI_IV degNum) (180 * degDen)) :=
    inIv_divNat (inIv_scaleInt pi_in_PI_IV degNum) (by omega)
  exact inIv_cosSin hin hok


lemma inVec2_add {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inVec2 (p + q) (v2Add a b) :=
  ⟨by simpa [v2Add] using inIv_add hp.1 hq.1, by simpa [v2Add] using inIv_add hp.2 hq.2⟩

lemma inVec2_sub {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inVec2 (p - q) (v2Sub a b) :=
  ⟨by simpa [v2Sub] using inIv_sub hp.1 hq.1, by simpa [v2Sub] using inIv_sub hp.2 hq.2⟩

lemma inVec2_scale {c : ℝ} {p : Plane} {ic : Iv} {a : Vec2Iv} (hc : inIv c ic) (hp : inVec2 p a) :
    inVec2 ((c : ℂ) * p) (v2Scale ic a) :=
  ⟨by simpa [v2Scale, Complex.mul_re] using inIv_mul hc hp.1,
   by simpa [v2Scale, Complex.mul_im] using inIv_mul hc hp.2⟩

lemma inIv_v2Dot {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inIv (dot2 p q) (v2Dot a b) :=
  inIv_add (inIv_mul hp.1 hq.1) (inIv_mul hp.2 hq.2)

lemma inIv_v2Cross {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inIv (cross2 p q) (v2Cross a b) :=
  inIv_sub (inIv_mul hp.1 hq.2) (inIv_mul hp.2 hq.1)

lemma inIv_v2Dist2 {p q : Plane} {a b : Vec2Iv} (hp : inVec2 p a) (hq : inVec2 q b) :
    inIv (‖p - q‖ ^ 2) (v2Dist2 a b) := by
  have heq : ‖p - q‖ ^ 2 = (p.re - q.re) ^ 2 + (p.im - q.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [heq]
  exact inIv_add (inIv_sq (inIv_sub hp.1 hq.1)) (inIv_sq (inIv_sub hp.2 hq.2))

lemma inVec2_refl60 {p : Plane} {a : Vec2Iv} (hp : inVec2 p a) :
    inVec2 (reflIso (Real.pi / 3) p) (v2Refl60 a) := by
  have hcos : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hre : (reflIso (Real.pi / 3) p).re = -(p.re / ((2 : Nat) : ℝ)) + p.im * (Real.sqrt 3 / 2) := by
    rw [reflIso_apply]
    simp only [Complex.mul_re, unitVec_re, unitVec_im, Complex.conj_re, Complex.conj_im, hcos, hsin]
    push_cast; ring
  have him : (reflIso (Real.pi / 3) p).im = p.re * (Real.sqrt 3 / 2) + p.im / ((2 : Nat) : ℝ) := by
    rw [reflIso_apply]
    simp only [Complex.mul_im, unitVec_re, unitVec_im, Complex.conj_re, Complex.conj_im, hcos, hsin]
    push_cast; ring
  have hs3h_nn : 0 ≤ S3H_IV.1 := by unfold S3H_IV; decide
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact inIv_add (inIv_neg (inIv_divNat hp.1 (by decide : 0 < 2)))
      (inIv_mulPos hp.2 sqrt3_half_in_S3H_IV hs3h_nn)
  · rw [him]
    exact inIv_add (inIv_mulPos hp.1 sqrt3_half_in_S3H_IV hs3h_nn)
      (inIv_divNat hp.2 (by decide : 0 < 2))

lemma lineInterIv_sound {n1 n2 p : Plane} {d1 d2 : ℝ}
    {in1 in2 : Vec2Iv} {id1 id2 : Iv}
    (hn1 : inVec2 n1 in1) (hd1 : inIv d1 id1)
    (hn2 : inVec2 n2 in2) (hd2 : inIv d2 id2)
    (hp1 : dot2 n1 p = d1) (hp2 : dot2 n2 p = d2)
    (hok : (lineInterIv in1 id1 in2 id2).2 = true) :
    inVec2 p (lineInterIv in1 id1 in2 id2).1 := by
  set detIv := v2Cross in1 in2
  have hnz : ¬ (detIv.1 ≤ 0 && detIv.2 ≥ 0) = true := by
    intro hbad
    unfold lineInterIv at hok
    simp only [detIv, hbad, ↓reduceIte] at hok
    cases hok
  have hdet_ne : detIv.1 > 0 ∨ detIv.2 < 0 := by
    have : ¬ (detIv.1 ≤ 0 ∧ detIv.2 ≥ 0) := by simpa using hnz
    omega
  have hdet_in : inIv (cross2 n1 n2) detIv := inIv_v2Cross hn1 hn2
  have hdetR_ne : cross2 n1 n2 ≠ 0 := by
    rcases hdet_ne with hpos | hneg
    · have : (0 : ℝ) < (detIv.1 : ℝ) / (ONE : ℝ) := div_pos (by exact_mod_cast hpos) one_pos_R
      linarith [hdet_in.1]
    · have : (detIv.2 : ℝ) / (ONE : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) one_pos_R
      linarith [hdet_in.2]
  have hpx_eq : p.re = (d1 * n2.im - d2 * n1.im) * (cross2 n1 n2)⁻¹ := by
    have hcr : (cross2 n1 n2) * p.re = d1 * n2.im - d2 * n1.im := by
      rw [← hp1, ← hp2]; unfold dot2 cross2; ring
    field_simp [hdetR_ne]; linarith
  have hpy_eq : p.im = (n1.re * d2 - n2.re * d1) * (cross2 n1 n2)⁻¹ := by
    have hcr : (cross2 n1 n2) * p.im = n1.re * d2 - n2.re * d1 := by
      rw [← hp1, ← hp2]; unfold dot2 cross2; ring
    field_simp [hdetR_ne]; linarith
  unfold lineInterIv
  simp only [detIv, hnz]
  have hidet := inIv_inv hdet_in hdet_ne
  refine ⟨?_, ?_⟩
  · rw [hpx_eq]
    exact inIv_mul (inIv_sub (inIv_mul hd1 hn2.2) (inIv_mul hd2 hn1.2)) hidet
  · rw [hpy_eq]
    exact inIv_mul (inIv_sub (inIv_mul hn1.1 hd2) (inIv_mul hn2.1 hd1)) hidet

lemma circleCircleUpperIv_sound {c1 c2 p : Plane} {ic1 ic2 : Vec2Iv} {flipSign : Bool}
    (hc1 : inVec2 c1 ic1) (hc2 : inVec2 c2 ic2)
    (hp1 : ‖p - c1‖ = 1) (hp2 : ‖p - c2‖ = 1)
    (hbranch : if flipSign then cross2 (c2 - c1) (p - (c1 + c2) / 2) ≤ 0
               else 0 ≤ cross2 (c2 - c1) (p - (c1 + c2) / 2))
    (hok : (circleCircleUpperIv ic1 ic2 flipSign).2 = true) :
    inVec2 p (circleCircleUpperIv ic1 ic2 flipSign).1 := by
  set dxIv := ivSub ic2.1 ic1.1
  set dyIv := ivSub ic2.2 ic1.2
  set d2Iv := ivAdd (ivSq dxIv) (ivSq dyIv)
  set rad2Iv := ivSub ONE_IV (ivDivNat d2Iv 4)
  set dIv := ivSqrt d2Iv
  have hguard : ¬ (d2Iv.1 ≤ 0 || rad2Iv.1 < 0 || dIv.1 ≤ 0) = true := by
    intro hbad
    unfold circleCircleUpperIv at hok
    simp only [dxIv, dyIv, d2Iv, rad2Iv, dIv, hbad, ↓reduceIte] at hok
    cases hok
  have hd2_pos : d2Iv.1 > 0 := by
    have : ¬ ((d2Iv.1 ≤ 0 ∨ rad2Iv.1 < 0) ∨ dIv.1 ≤ 0) := by simpa using hguard
    omega
  have hrad2_nn : rad2Iv.1 ≥ 0 := by
    have : ¬ ((d2Iv.1 ≤ 0 ∨ rad2Iv.1 < 0) ∨ dIv.1 ≤ 0) := by simpa using hguard
    omega
  have hd_iv_pos : dIv.1 > 0 := by
    have : ¬ ((d2Iv.1 ≤ 0 ∨ rad2Iv.1 < 0) ∨ dIv.1 ≤ 0) := by simpa using hguard
    omega
  set dx := c2.re - c1.re
  set dy := c2.im - c1.im
  set d2 := dx ^ 2 + dy ^ 2
  set rad2 := 1 - d2 / ((4 : Nat) : ℝ)
  have hdx_in : inIv dx dxIv := inIv_sub hc2.1 hc1.1
  have hdy_in : inIv dy dyIv := inIv_sub hc2.2 hc1.2
  have hd2_in : inIv d2 d2Iv := inIv_add (inIv_sq hdx_in) (inIv_sq hdy_in)
  have hrad2_in : inIv rad2 rad2Iv := inIv_sub inIv_one (inIv_divNat hd2_in (by decide : 0 < 4))
  have hd2_posR : 0 < d2 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hd2_pos) one_pos_R) hd2_in.1
  have hrad2_nnR : 0 ≤ rad2 :=
    le_trans (div_nonneg (by exact_mod_cast hrad2_nn) one_pos_R.le) hrad2_in.1
  set d := Real.sqrt d2
  set h := Real.sqrt rad2
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd2_posR
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = d2 := Real.sq_sqrt hd2_posR.le
  have hh_sq : h ^ 2 = rad2 := Real.sq_sqrt hrad2_nnR
  set mx := (c1.re + c2.re) / ((2 : Nat) : ℝ)
  set my := (c1.im + c2.im) / ((2 : Nat) : ℝ)
  set wx := p.re - mx
  set wy := p.im - my
  have hnorm1 : (p.re - c1.re) ^ 2 + (p.im - c1.im) ^ 2 = 1 := by
    have hsq : ‖p - c1‖ ^ 2 = 1 := by rw [hp1]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    linarith only [hsq]
  have hnorm2 : (p.re - c2.re) ^ 2 + (p.im - c2.im) ^ 2 = 1 := by
    have hsq : ‖p - c2‖ ^ 2 = 1 := by rw [hp2]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
    linarith only [hsq]
  have horth : wx * dx + wy * dy = 0 := by
    have hsub : ((p.re - c1.re) ^ 2 + (p.im - c1.im) ^ 2) -
        ((p.re - c2.re) ^ 2 + (p.im - c2.im) ^ 2) = 0 := by linarith only [hnorm1, hnorm2]
    dsimp only [wx, wy, mx, my, dx, dy]; push_cast; linarith only [hsub]
  have hw_sq : wx ^ 2 + wy ^ 2 = rad2 := by
    have hadd : ((p.re - c1.re) ^ 2 + (p.im - c1.im) ^ 2) +
        ((p.re - c2.re) ^ 2 + (p.im - c2.im) ^ 2) = 2 := by linarith only [hnorm1, hnorm2]
    have halg : 2 * (wx ^ 2 + wy ^ 2) + d2 / 2 =
        ((p.re - c1.re) ^ 2 + (p.im - c1.im) ^ 2) +
        ((p.re - c2.re) ^ 2 + (p.im - c2.im) ^ 2) := by
      dsimp only [wx, wy, mx, my, d2, dx, dy]; push_cast; ring
    dsimp only [rad2]; push_cast; linarith only [hadd, halg]
  have hcross_sq : (dx * wy - dy * wx) ^ 2 = (h * d) ^ 2 := by
    have hlag : (dx * wy - dy * wx) ^ 2 + (wx * dx + wy * dy) ^ 2 = d2 * (wx ^ 2 + wy ^ 2) := by
      dsimp only [d2]; ring
    rw [horth, hw_sq] at hlag
    rw [mul_pow, hh_sq, hd_sq]; linarith only [hlag]
  have hcross_val : cross2 (c2 - c1) (p - (c1 + c2) / 2) = dx * wy - dy * wx := by
    unfold cross2
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im]
    dsimp only [dx, dy, wx, wy, mx, my]; push_cast; ring
  have hd_in : inIv d dIv := inIv_sqrt hd2_in (Int.le_of_lt hd2_pos)
  have hh_in : inIv h (ivSqrt rad2Iv) := inIv_sqrt hrad2_in hrad2_nn
  have hhd_in : inIv (h / d) (ivDiv (ivSqrt rad2Iv) dIv) :=
    inIv_div hh_in hd_in (Or.inl hd_iv_pos)
  have hmx_in : inIv mx (ivDivNat (ivAdd ic1.1 ic2.1) 2) :=
    inIv_divNat (inIv_add hc1.1 hc2.1) (by decide : 0 < 2)
  have hmy_in : inIv my (ivDivNat (ivAdd ic1.2 ic2.2) 2) :=
    inIv_divNat (inIv_add hc1.2 hc2.2) (by decide : 0 < 2)
  unfold circleCircleUpperIv
  simp only [dxIv, dyIv, d2Iv, rad2Iv, dIv, hguard]
  cases flipSign
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
    rw [hcross_val] at hbranch
    have hhd_nn : 0 ≤ h * d := mul_nonneg hh_nn hd_pos.le
    have hcr_eq : dx * wy - dy * wx = h * d := by nlinarith only [hcross_sq, hbranch, hhd_nn]
    have hwx_alg : (dx ^ 2 + dy ^ 2) * wx = dx * (wx * dx + wy * dy) - dy * (dx * wy - dy * wx) := by ring
    have hwy_alg : (dx ^ 2 + dy ^ 2) * wy = dy * (wx * dx + wy * dy) + dx * (dx * wy - dy * wx) := by ring
    have hpx : p.re = mx - (h / d) * dy := by
      have h1 : d ^ 2 * wx = -(h * d) * dy := by
        rw [hd_sq]; dsimp only [d2]; rw [hwx_alg, horth, hcr_eq]; ring
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hmul : wx * d = -(h * dy) := mul_left_cancel₀ hd_ne <| by
        calc d * (wx * d) = d ^ 2 * wx := by ring
          _ = -(h * d) * dy := h1
          _ = d * -(h * dy) := by ring
      have h2 : wx = -(h / d) * dy := by field_simp [hd_ne]; linarith only [hmul]
      dsimp only [wx] at h2; linarith only [h2]
    have hpy : p.im = my + (h / d) * dx := by
      have h1 : d ^ 2 * wy = (h * d) * dx := by
        rw [hd_sq]; dsimp only [d2]; rw [hwy_alg, horth, hcr_eq]; ring
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hmul : wy * d = h * dx := mul_left_cancel₀ hd_ne <| by
        calc d * (wy * d) = d ^ 2 * wy := by ring
          _ = (h * d) * dx := h1
          _ = d * (h * dx) := by ring
      have h2 : wy = (h / d) * dx := by field_simp [hd_ne]; linarith only [hmul]
      dsimp only [wy] at h2; linarith only [h2]
    exact ⟨by rw [hpx]; exact inIv_sub hmx_in (inIv_mul hhd_in hdy_in),
           by rw [hpy]; exact inIv_add hmy_in (inIv_mul hhd_in hdx_in)⟩
  · simp only [↓reduceIte] at hbranch ⊢
    rw [hcross_val] at hbranch
    have hhd_nn : 0 ≤ h * d := mul_nonneg hh_nn hd_pos.le
    have hcr_eq : dx * wy - dy * wx = -(h * d) := by nlinarith only [hcross_sq, hbranch, hhd_nn]
    have hwx_alg : (dx ^ 2 + dy ^ 2) * wx = dx * (wx * dx + wy * dy) - dy * (dx * wy - dy * wx) := by ring
    have hwy_alg : (dx ^ 2 + dy ^ 2) * wy = dy * (wx * dx + wy * dy) + dx * (dx * wy - dy * wx) := by ring
    have hpx : p.re = mx + (h / d) * dy := by
      have h1 : d ^ 2 * wx = (h * d) * dy := by
        rw [hd_sq]; dsimp only [d2]; rw [hwx_alg, horth, hcr_eq]; ring
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hmul : wx * d = h * dy := mul_left_cancel₀ hd_ne <| by
        calc d * (wx * d) = d ^ 2 * wx := by ring
          _ = (h * d) * dy := h1
          _ = d * (h * dy) := by ring
      have h2 : wx = (h / d) * dy := by field_simp [hd_ne]; linarith only [hmul]
      dsimp only [wx] at h2; linarith only [h2]
    have hpy : p.im = my - (h / d) * dx := by
      have h1 : d ^ 2 * wy = -(h * d) * dx := by
        rw [hd_sq]; dsimp only [d2]; rw [hwy_alg, horth, hcr_eq]; ring
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hmul : wy * d = -(h * dx) := mul_left_cancel₀ hd_ne <| by
        calc d * (wy * d) = d ^ 2 * wy := by ring
          _ = -(h * d) * dx := h1
          _ = d * -(h * dx) := by ring
      have h2 : wy = -(h / d) * dx := by field_simp [hd_ne]; linarith only [hmul]
      dsimp only [wy] at h2; linarith only [h2]
    exact ⟨by rw [hpx]; exact inIv_add hmx_in (inIv_mul hhd_in hdy_in),
           by rw [hpy]; exact inIv_sub hmy_in (inIv_mul hhd_in hdx_in)⟩

end C13b
