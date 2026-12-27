/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellPlane
import Esgk.ShellSmall

/-! # Radial cells and shell bounds

The first cell ends at 63. The intermediate cells have width three up to 87.
The last two cells cover [87, 89] and [89, 90].
-/

namespace Esgk.ShellBalance

open EuclideanGeometry Finset

noncomputable def cellOf (a : ℝ) : Fin 11 :=
  if 89 ≤ a then 10
  else ⟨min ⌊(a - 60) / 3⌋₊ 9, (min_le_right _ _).trans_lt (by decide)⟩

theorem cellOf_mem {a : ℝ} (h : a ∈ Set.Icc (innerEdgeRadius : ℝ) 90) :
    a ∈ Set.Icc (lowerEdgeRadius (cellOf a).val : ℝ) (upperEdgeRadius (cellOf a).val : ℝ) := by
  by_cases ha89 : 89 ≤ a
  · simpa [cellOf, ha89, lowerEdgeRadius, upperEdgeRadius] using
      (show a ∈ Set.Icc (89 : ℝ) 90 from ⟨ha89, h.2⟩)
  simp only [cellOf, if_neg ha89]
  set j := min ⌊(a - 60) / 3⌋₊ 9
  have hj9 : j ≤ 9 := min_le_right _ _
  change a ∈ Set.Icc (lowerEdgeRadius j : ℝ) (upperEdgeRadius j : ℝ)
  constructor
  · by_cases hj : j = 0
    · simpa [lowerEdgeRadius, hj] using h.1
    · have ha60 : 60 ≤ a := by
        by_contra! ha60
        have hf : ⌊(a - 60) / 3⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith only [ha60])
        exact hj (by simp [j, hf])
      have hlo := Nat.floor_le (show 0 ≤ (a - 60) / 3 by linarith only [ha60])
      have hcell : (j : ℝ) ≤ (⌊(a - 60) / 3⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
      have hj10 : j ≠ 10 := by omega
      have hj11 : j ≠ 11 := by omega
      simp only [lowerEdgeRadius, if_neg hj, if_neg hj10, if_neg hj11,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hlo, hcell]
  · by_cases hjlast : j = 9
    · simpa [upperEdgeRadius, lowerEdgeRadius, hjlast] using (lt_of_not_ge ha89).le
    have hfloor : j = ⌊(a - 60) / 3⌋₊ := by
      apply min_eq_left
      by_contra! h
      exact hjlast (min_eq_right h.le)
    have hj0 : j + 1 ≠ 0 := by omega
    have hj10 : j + 1 ≠ 10 := by omega
    have hj11 : j + 1 ≠ 11 := by omega
    have hhi := Nat.lt_floor_add_one ((a - 60) / 3)
    rw [← hfloor] at hhi
    simp only [upperEdgeRadius, lowerEdgeRadius, if_neg hj0, if_neg hj10, if_neg hj11,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hhi]

theorem scaled_triangle (o z p : Point) {s : ℝ} (hs : 0 < s) :
    dist z o * s ≤ dist p o * s + dist z p * s ∧
    dist p o * s ≤ dist z o * s + dist z p * s ∧
    dist z p * s ≤ dist z o * s + dist p o * s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, ← add_mul]
    exact mul_le_mul_of_nonneg_right (dist_triangle z p o) hs.le
  · rw [add_comm, ← add_mul, dist_comm z p]
    exact mul_le_mul_of_nonneg_right (dist_triangle p z o) hs.le
  · rw [← add_mul, dist_comm p o]
    exact mul_le_mul_of_nonneg_right (dist_triangle z o p) hs.le

theorem shell_facts {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (o : Point) (s : ℝ) (hs : 0 < s)
    (ann : ∀ z, dist (p z) o * s ∈ Set.Icc (innerEdgeRadius : ℝ) 90)
    (z : Fin n) (r : ℝ) (hr : r ∈ OrderedDistanceValues p) :
    0 < r*s ∧ r*s ≤ 180 ∧ (DistanceOutNeighborsAtValue p z r).card ≤ 3 ∧
    ∀ a ∈ DistanceOutNeighborsAtValue p z r, dist (p z) (p a) * s = r*s := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hr
  have hne : i ≠ j := (mem_filter.mp hij).2
  refine ⟨mul_pos (dist_pos.mpr (hp.ne hne)) hs, ?_,
    distanceOutNeighborsAtValue_card_le_three hp hgp z _, ?_⟩
  · exact (scaled_triangle o (p i) (p j) hs).2.2.trans
      (by linarith only [(ann i).2, (ann j).2])
  · intro a ha
    exact congrArg (· * s) (mem_filter.mp ha).2.2

end Esgk.ShellBalance
