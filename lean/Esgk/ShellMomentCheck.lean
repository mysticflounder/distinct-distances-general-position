/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic
import Esgk.ShellGrid

/-! # Integer check of the moment budget

The two squared radii occur affinely in the moment, so they can be maximized
independently. All lengths are in units of 1/90 and weights in units of 10⁻⁸.
The budget includes an extra 10⁸ for every leaf.
-/

namespace Esgk.ShellBalance

private def intH (j : ℕ) : ℤ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => -6501757
  | 5 => -7181509
  | 6 => -8415691
  | 7 => -9771204
  | 8 => -11165953
  | 9 => -11570313
  | _ => -15630693

private def intV (j : ℕ) : ℤ :=
  match j with
  | 0 => 17977844
  | 1 => 19187680
  | 2 => 21232616
  | 3 => 22871219
  | 4 => 7190702
  | 5 => 6679562
  | 6 => 6021686
  | 7 => 4449156
  | 8 => 1262730
  | 9 => -437607
  | _ => -1270527

private theorem rowH_int (j : Fin 11) : rowH j = (intH j : ℝ) / 100000000 := by
  fin_cases j <;> norm_num [rowH, intH]

private theorem rowV_int (j : Fin 11) : rowV j = (intV j : ℝ) / 100000000 := by
  fin_cases j <;> norm_num [rowV, intV]

/-- Clear 10⁸ times the common denominator 32400 of the normalized squares
and the deficit ratio. Maximizing both summands checks all four corners. -/
def momentOK (j i d y budget : ℕ) : Bool :=
  let h := intH j
  let v := intV j
  let D : ℤ := d
  let I : ℤ := i
  let cr := (D - 6) * (-6413896) + (3 - D) * h
  let ca := D * h
  decide (
    32400 * (D * (37962963 - 2 * 6413896 - h) + (y : ℤ) * D * (3 - D) + budget) +
      v * (4500 * D - 32400 * (3 - D)) +
      4 * (max (cr * I ^ 2) (cr * (I + 1) ^ 2) +
        max (ca * (lowerEdgeRadius j : ℤ) ^ 2) (ca * (upperEdgeRadius j : ℤ) ^ 2)) ≤
    32400 * 100000000 * (1 + D))

private lemma coeff_sq_le_max {l t u : ℝ} (c : ℝ) (hl : 0 ≤ l)
    (ht : t ∈ Set.Icc l u) : c * t ^ 2 ≤ max (c * l ^ 2) (c * u ^ 2) := by
  rcases le_total c 0 with h | h
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hl ht.1 2) h)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hl.trans ht.1) ht.2 2) h)

/-- An accepted integer budget works for every pair of radii in its closed box. -/
theorem momentOK_sound {j : Fin 11} {i d y budget : ℕ} {a r : ℝ}
    (ok : momentOK j.val i d y budget = true)
    (ha : a ∈ Set.Icc (lowerEdgeRadius j.val : ℝ) (upperEdgeRadius j.val : ℝ))
    (hr : r ∈ Set.Icc (i : ℝ) (i + 1)) :
    moment j (a / 90) (r / 90) d + (y : ℝ) / 100000000 * d * (3 - (d : ℝ)) +
      (budget : ℝ) / 100000000 ≤ 1 + d := by
  unfold momentOK at ok
  dsimp only at ok
  have hok := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true ok)
  push_cast at hok
  have har := coeff_sq_le_max ((d : ℝ) * (intH j : ℝ)) (by positivity) ha
  have hrr := coeff_sq_le_max (((d : ℝ) - 6) * (-6413896) + (3 - d) * (intH j : ℝ))
    (by positivity) hr
  rw [moment, rowH_int, rowV_int]
  linarith only [hok, har, hrr]

end Esgk.ShellBalance
