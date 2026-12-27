/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellGrid
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Weighted partial matching for equidistant shells

The type E indexes unordered edges. A source e with α e = 2 has image κ e.
L and H are the supporting line and bisector potentials, already evaluated.
No choice of grid or coefficient is required for the comparison.
-/

namespace Esgk.ShellBalance

open Finset

/-- Each missing source can lose at most one copy of the potential bound.
Using the potential deficit on the image removes any cardinality casts. -/
theorem offset_comparison {E : Type*} (edges dom : Finset E)
    (κ : E → E) (α H L : E → ℝ) (Y : ℝ)
    (sub : dom ⊆ edges) (maps : ∀ e ∈ dom, κ e ∈ edges)
    (inj : Set.InjOn κ ↑dom)
    (matchOffset : ∀ e ∈ dom, H e = L (κ e))
    (onDom : ∀ e ∈ dom, α e = 2)
    (offDom : ∀ e ∈ edges, e ∉ dom → α e ≤ 1)
    (hY : 0 ≤ Y) (hH : ∀ e ∈ edges, 0 ≤ H e) (hL : ∀ e ∈ edges, L e ≤ Y) :
    0 ≤ ∑ e ∈ edges, (H e - L e + Y * (2 - α e)) := by
  classical
  have hs : dom.image κ ⊆ edges := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact maps e he
  have him : ∑ e ∈ dom.image κ, (Y - L e) ≤ ∑ e ∈ edges, (Y - L e) :=
    sum_le_sum_of_subset_of_nonneg hs fun e he _ ↦ sub_nonneg.mpr (hL e he)
  rw [sum_image inj] at him
  have hdom : ∑ e ∈ dom, (Y - H e - Y * (2 - α e)) ≤ ∑ e ∈ edges, (Y - L e) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) him
    intro e he
    rw [matchOffset e he, onDom e he]
    ring
  have hfull : ∑ e ∈ edges, (Y - H e - Y * (2 - α e)) ≤ ∑ e ∈ edges, (Y - L e) := by
    rw [← sum_sdiff sub]
    refine le_trans (add_le_of_nonpos_left (sum_nonpos ?_)) hdom
    intro e he
    obtain ⟨hm, hn⟩ := mem_sdiff.mp he
    have hp := mul_nonneg hY (sub_nonneg.mpr (offDom e hm hn))
    linarith [hH e hm]
  have h := sub_nonneg.mpr hfull
  rw [← sum_sub_distrib] at h
  refine le_trans h (le_of_eq (sum_congr rfl ?_))
  intro e _
  ring

/-- Combine the matched offsets with a nonnegative base weight.
Each source is counted twice as a directed arm and α times as a base. -/
theorem pair_balance {E : Type*} (edges dom : Finset E)
    (κ : E → E) (α H L W : E → ℝ) (Y : ℝ)
    (sub : dom ⊆ edges) (maps : ∀ e ∈ dom, κ e ∈ edges)
    (inj : Set.InjOn κ ↑dom)
    (matchOffset : ∀ e ∈ dom, H e = L (κ e))
    (onDom : ∀ e ∈ dom, α e = 2)
    (offDom : ∀ e ∈ edges, e ∉ dom → α e ≤ 1)
    (hY : 0 ≤ Y) (hH : ∀ e ∈ edges, 0 ≤ H e) (hL : ∀ e ∈ edges, L e ≤ Y)
    (hW : ∀ e ∈ edges, 0 ≤ W e) :
    0 ≤ ∑ e ∈ edges,
      (2 * (W e + H e - L e) - α e * W e + 2 * Y * (2 - α e)) := by
  have bound := offset_comparison edges dom κ α H L Y sub maps inj matchOffset
    onDom offDom hY hH hL
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) bound
  rw [mul_sum] at h
  refine le_trans h (sum_le_sum ?_)
  intro e he
  have ha : α e ≤ 2 := by
    by_cases hd : e ∈ dom
    · exact (onDom e hd).le
    · linarith [offDom e he hd]
  linarith [mul_nonneg (sub_nonneg.mpr ha) (hW e he)]


/-- Given the scaled row identities, compute the exact error term
in replacing n by the number of non-diagonal arms. -/
theorem row_balance {R : Type*} (palette : Finset R) (d r : R → ℝ)
    (n a h v q D : ℝ)
    (arms : ∑ i ∈ palette, d i = n - 1)
    (defect : ∑ i ∈ palette, (3 - d i) = 3 * D - n + 1)
    (moment : ∑ i ∈ palette, (3 - d i) * r i ^ 2 = n * (1 - a ^ 2)) :
    h * (1 - a ^ 2) + v * ((1 + q) * (n - 1) - 3 * D) = ∑ i ∈ palette,
      (h * ((3 - d i) * r i ^ 2 - d i * (1 - a ^ 2)) +
       v * (q * d i - (3 - d i))) := by
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, arms, moment, defect]
  ring

/-- The total squared radius term can use either sign of multiplier. -/
theorem global_moment {I : Type*} (shells : Finset I) (d r : I → ℝ)
    (n S M : ℝ)
    (arms : ∑ i ∈ shells, d i = n * (n - 1))
    (mass : ∑ i ∈ shells, d i * r i ^ 2 = 2 * n * S)
    (capacity : 3 * (∑ i ∈ shells, r i ^ 2) = n * (n + S)) :
    ∑ i ∈ shells, M * (2 * d i - (6 - d i) * r i ^ 2) = -2 * M * n := by
  have h : ∑ i ∈ shells, (6 - d i) * r i ^ 2 = 2 * n ^ 2 := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, mass]
    linarith
  rw [← mul_sum, sum_sub_distrib, h, ← mul_sum, arms]
  ring

/-- Integer weights for the eleven radial cells, divided by the common scale. -/
noncomputable def rowH (j : Fin 11) : ℝ :=
  (match (j : ℕ) with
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
    | _ => -15630693) / 100000000

/-- Deficit multiplier for the selected cell. -/
noncomputable def rowV (j : Fin 11) : ℝ :=
  (match (j : ℕ) with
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
    | _ => -1270527) / 100000000

/-- Lower price for a center in cell j after summing over the palette.
The radius has been replaced by its lower endpoint, using rowH ≤ 0. -/
noncomputable def cellCost (j : Fin 11) (n D : ℝ) : ℝ :=
  (37962963 / 100000000) * (n - 1) + 2 * (6413896 / 100000000) +
    rowH j * (1 - ((lowerEdgeRadius j.val : ℝ) / 90) ^ 2) +
    rowV j * (41 / 36 * (n - 1) - 3 * D)

/-- Each cell price gives the common affine bound. -/
theorem cell_bounds (j : Fin 11) {n D : ℝ} (hn : 2 ≤ n) (hc : cellCost j n D ≤ D) :
    41 / 108 * n - 61 / 200 < D := by
  fin_cases j <;> norm_num [cellCost, rowH, rowV, lowerEdgeRadius, innerEdgeRadius] at hc <;>
    linarith only [hn, hc]

/-- If the sum of the center prices is at most nD, some price is at most D.
This also handles configurations in which some radial cells are empty. -/
theorem finite_bound {n : ℕ} {D : ℝ} (hn : 2 ≤ n) (cell : Fin n → Fin 11)
    (inside : (∑ z, cellCost (cell z) (n : ℝ) D) ≤ n * D) :
    41 / 108 * (n : ℝ) - 61 / 200 < D := by
  have hex : ∃ z, cellCost (cell z) (n : ℝ) D ≤ D := by
    by_contra! hbad
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hlt : (∑ _z : Fin n, D) < ∑ z, cellCost (cell z) (n : ℝ) D :=
      sum_lt_sum_of_nonempty hne fun z _ ↦ hbad z
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    exact (not_lt.mpr inside) hlt
  obtain ⟨z, hz⟩ := hex
  exact cell_bounds _ (by exact_mod_cast hn) hz


/-- The loss 61/200 costs fewer than 33 units of 1/108. -/
theorem integral_bound {n D : ℕ}
    (h : 41 / 108 * (n : ℝ) - 61 / 200 < (D : ℝ)) :
    41 * n ≤ 108 * D + 32 := by
  have hr : 41 * (n : ℝ) < 108 * (D : ℝ) + 33 := by linarith only [h]
  have hi : 41 * n < 108 * D + 33 := by exact_mod_cast hr
  omega

/-- Return to an affine inequality with a convenient strict constant. -/
theorem round_bound {n D : ℕ} (h : 41 * n ≤ 108 * D + 32) :
    41 / 108 * (n : ℝ) - 3 / 10 < (D : ℝ) := by
  have hr : 41 * (n : ℝ) ≤ 108 * (D : ℝ) + 32 := by exact_mod_cast h
  linarith only [hr]

theorem three_eighths {n D : ℕ} (hn : 64 < n)
    (h : 41 / 108 * (n : ℝ) - 3 / 10 < (D : ℝ)) :
    3 * n < 8 * D := by
  have hm : (65 : ℝ) ≤ n := by exact_mod_cast (show 65 ≤ n by omega)
  have ht : 3 * (n : ℝ) < 8 * (D : ℝ) := by linarith only [h, hm]
  exact_mod_cast ht

end Esgk.ShellBalance
