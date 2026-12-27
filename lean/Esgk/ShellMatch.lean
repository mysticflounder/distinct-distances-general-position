/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

import Esgk.ShellBasic
import Esgk.AnnularClosePairCounting

/-!
# Matching the two offsets in the shell balance inequality

Two distinct centers equidistant from the endpoints of an edge determine its
perpendicular bisector. We identify the two scalar distance formulas used in
the matching argument for inequality (2), allowing a common rescaling.
-/

namespace Esgk.ShellBalance

private theorem radicand_eq (o a b : Point) (s : ℝ) (hs : 0 < s) (hab : a ≠ b) :
    ((dist a o * s) ^ 2 + (dist b o * s) ^ 2) / 2 - (dist a b * s) ^ 2 / 4 -
        ((dist a o * s) ^ 2 - (dist b o * s) ^ 2) ^ 2 / (4 * (dist a b * s) ^ 2) =
      ((a 0 - o 0) * (a 1 - b 1) - (a 1 - o 1) * (a 0 - b 0)) ^ 2 * s ^ 2 /
        dist a b ^ 2 := by
  have hd := sq_pos_of_pos (dist_pos.mpr hab)
  simp only [mul_pow, point_dist_sq_coordinates] at hd ⊢
  field_simp
  ring

/-- Squaring the support offset recovers its radicand for a genuine edge. -/
theorem line_sq (o a b : Point) (s : ℝ) (hs : 0 < s) (hab : a ≠ b) :
    line (dist a o * s) (dist b o * s) (dist a b * s) ^ 2 =
      ((dist a o * s) ^ 2 + (dist b o * s) ^ 2) / 2 - (dist a b * s) ^ 2 / 4 -
        ((dist a o * s) ^ 2 - (dist b o * s) ^ 2) ^ 2 / (4 * (dist a b * s) ^ 2) := by
  unfold line
  apply Real.sq_sqrt
  rw [radicand_eq o a b s hs hab]
  positivity

private theorem orthogonal_sq (x y p q d e : ℝ) (h : p * d + q * e = 0) :
    (x * p + y * q) ^ 2 * (d ^ 2 + e ^ 2) =
      (x * e - y * d) ^ 2 * (p ^ 2 + q ^ 2) := by
  linear_combination
    (2 * (x * p + y * q) * (x * d + y * e) - (x ^ 2 + y ^ 2) * (p * d + q * e)) * h

/-- The bisector offset of an edge is the support offset of its two centers. -/
theorem bis_eq_line (o a b u v : Point) (s : ℝ) (hs : 0 < s) (hab : a ≠ b) (huv : u ≠ v)
    (hu : dist u a = dist u b) (hv : dist v a = dist v b) :
    bis (dist a o * s) (dist b o * s) (dist a b * s) =
      line (dist u o * s) (dist v o * s) (dist u v * s) := by
  have hu₂ : dist u a ^ 2 = dist u b ^ 2 := by rw [hu]
  have hv₂ : dist v a ^ 2 = dist v b ^ 2 := by rw [hv]
  simp only [point_dist_sq_coordinates] at hu₂ hv₂
  have hperp : (a 0 - b 0) * (u 0 - v 0) + (a 1 - b 1) * (u 1 - v 1) = 0 := by
    linear_combination (hv₂ - hu₂) / 2
  have hdiff : (dist a o * s) ^ 2 - (dist b o * s) ^ 2 =
      2 * ((u 0 - o 0) * (a 0 - b 0) + (u 1 - o 1) * (a 1 - b 1)) * s ^ 2 := by
    simp only [mul_pow, point_dist_sq_coordinates]
    linear_combination s ^ 2 * hu₂
  have hd := dist_pos.mpr hab
  have hr := dist_pos.mpr huv
  apply (pow_left_inj₀ (by unfold bis; positivity) (by unfold line; positivity) two_ne_zero).mp
  rw [line_sq o u v s hs huv, radicand_eq o u v s hs huv, bis, div_pow, sq_abs, hdiff]
  field_simp
  simp only [point_dist_sq_coordinates]
  linear_combination orthogonal_sq (u 0 - o 0) (u 1 - o 1) _ _ _ _ hperp

end Esgk.ShellBalance
