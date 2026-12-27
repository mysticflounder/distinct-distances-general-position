/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellOffsets
import Esgk.ShellGrid

/-! Natural-number certificate for the bisector and line offset bins. -/
namespace Esgk.ShellBalance

private def bisCorner (x y i hi : ℕ) : Bool :=
  Nat.ble (10*x*x + 1) (10*y*y + 18*i*(hi+1))

private def lineCorner (x y z lo : ℕ) : Bool :=
  let X := x*x
  let Y := y*y
  let Z := z*z
  Nat.ble (324*Z*lo*lo + 100*(Z*Z + X*X + Y*Y)) (200*((X+Y)*Z + X*Y))

private def lineCorners (al ah bl bh i lo : ℕ) : Bool :=
  lineCorner al bl i lo && lineCorner al bl (i+1) lo &&
  lineCorner al bh i lo && lineCorner al bh (i+1) lo &&
  lineCorner ah bl i lo && lineCorner ah bl (i+1) lo &&
  lineCorner ah bh i lo && lineCorner ah bh (i+1) lo

/-- Bounds in units of 9/10. The upper index allows the entire bin up to
its open right endpoint. At zero arm length we use the full offset range. -/
def offsetOK (j i k hi lo : ℕ) : Bool :=
  let al := lowerEdgeRadius j
  let ah := upperEdgeRadius j
  let bl := lowerEdgeRadius k
  let bh := upperEdgeRadius k
  Nat.ble hi 100 && Nat.ble lo 100 &&
    (Nat.ble 100 hi || (Nat.ble 1 i && bisCorner ah bl i hi && bisCorner bh al i hi)) &&
    (Nat.ble lo 0 || (Nat.ble 1 i && lineCorners al ah bl bh i lo))

private theorem bisCorner_sound {x y i hi : ℕ} (h : bisCorner x y i hi = true) :
    10*((x:ℝ)^2 - (y:ℝ)^2) < 18*i*((hi:ℝ)+1) := by
  simp only [bisCorner, Nat.ble_eq] at h
  have h' : 10*(x:ℝ)*x + 1 ≤ 10*(y:ℝ)*y + 18*i*((hi:ℝ)+1) := by exact_mod_cast h
  linarith only [h']

private theorem lineCorner_sound {x y z lo : ℕ} (h : lineCorner x y z lo = true) :
    4*(z:ℝ)^2*(9*(lo:ℝ)/10)^2 ≤
      2*((x:ℝ)^2+(y:ℝ)^2)*(z:ℝ)^2-(z:ℝ)^4-((x:ℝ)^2-(y:ℝ)^2)^2 := by
  simp only [lineCorner, Nat.ble_eq] at h
  have h' : 324*((z:ℝ)*z)*lo*lo +
      100*((z*z:ℝ)*(z*z) + (x*x:ℝ)*(x*x) + (y*y:ℝ)*(y*y)) ≤
      200*(((x*x:ℝ)+y*y)*(z*z) + (x*x:ℝ)*(y*y)) := by exact_mod_cast h
  linarith only [h']

private theorem lineCorners_sound {al ah bl bh i lo : ℕ} (h : lineCorners al ah bl bh i lo = true) :
    ∀ x : ℝ, x = al ∨ x = ah → ∀ y : ℝ, y = bl ∨ y = bh →
    ∀ z : ℝ, z = i ∨ z = ((i+1 : ℕ) : ℝ) →
      4*z^2*(9*(lo:ℝ)/10)^2 ≤ 2*(x^2+y^2)*z^2-z^4-(x^2-y^2)^2 := by
  simp only [lineCorners, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩
  rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) <;> apply lineCorner_sound <;> assumption

private theorem bisCorners_sound {al ah bl bh i hi : ℕ} {a r b : ℝ}
    (ha : a ∈ Set.Icc (al:ℝ) ah) (hb : b ∈ Set.Icc (bl:ℝ) bh)
    (hi₀ : 1 ≤ i) (hr : (i:ℝ) ≤ r)
    (h₁ : bisCorner ah bl i hi = true) (h₂ : bisCorner bh al i hi = true) :
    10 * bis a b r < 9 * ((hi:ℝ)+1) := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from hi₀)
  let m := max 0 (max ((ah:ℝ)^2 - (bl:ℝ)^2) ((bh:ℝ)^2 - (al:ℝ)^2))
  have hm : 10*m < 18*i*((hi:ℝ)+1) := by
    unfold m
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10),
      mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    exact max_lt (by rw [mul_zero]; positivity) (max_lt (bisCorner_sound h₁) (bisCorner_sound h₂))
  have hd : 0 < 2*(i:ℝ) := by positivity
  have hbis : bis a b r ≤ m / (2*i) := by
    refine bis_le_of_box (by positivity) ha.1 ha.2 (by positivity) hb.1 hb.2 hi' hr
      (div_nonneg (le_max_left _ _) hd.le) ?_ ?_
    · rw [mul_div_cancel₀ _ hd.ne']
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [mul_div_cancel₀ _ hd.ne']
      exact (le_max_right _ _).trans (le_max_right _ _)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbis (by norm_num : (0:ℝ) ≤ 10)) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hd]
  linarith only [hm]

theorem offsetOK_sound {j i k hi lo : ℕ} {a r b : ℝ} (ok : offsetOK j i k hi lo = true)
    (ha : a ∈ Set.Icc (lowerEdgeRadius j : ℝ) (upperEdgeRadius j : ℝ)) (hr : r ∈ Set.Icc (i:ℝ) (i+1))
    (hb : b ∈ Set.Icc (lowerEdgeRadius k : ℝ) (upperEdgeRadius k : ℝ)) (hr0 : 0 < r)
    (ha90 : a ≤ 90) (hb90 : b ≤ 90) (hab : a ≤ b+r) (hba : b ≤ a+r) :
    hi ≤ 100 ∧ lo ≤ 100 ∧ 10 * bis a b r < 9 * ((hi:ℝ)+1) ∧ 9 * lo ≤ 10 * line a b r := by
  simp only [offsetOK, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at ok
  rcases ok with ⟨⟨⟨hhi, hlo⟩, hu⟩, hl⟩
  refine ⟨hhi, hlo, ?_, ?_⟩
  · rcases hu with hu | ⟨⟨hi₀, h₁⟩, h₂⟩
    · have hub := bis_le_ninety (le_trans (by positivity) ha.1) ha90
        (le_trans (by positivity) hb.1) hb90 hr0 hab hba
      have : (100:ℝ) ≤ hi := by exact_mod_cast hu
      linarith only [this, hub]
    · exact bisCorners_sound ha hb hi₀ hr.1 h₁ h₂
  · rcases hl with hl | ⟨hi₀, hc⟩
    · rw [Nat.eq_zero_of_le_zero hl, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by norm_num) (line_nonneg _ _ _)
    · have hi' : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i from hi₀)
      have hr' : r ≤ ((i+1 : ℕ):ℝ) := by push_cast; exact hr.2
      have hlb := le_line_of_box (by positivity) ha.1 ha.2 (by positivity) hb.1 hb.2
        hi' hr.1 hr' (lineCorners_sound hc)
      linarith only [hlb]

end Esgk.ShellBalance
