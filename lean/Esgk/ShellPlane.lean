/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic

/-! # Arm coordinates for the weighted shell argument

The arms and bases of the shell enumeration are described in
`docs/skeptic-erdos98-shell-bound-2026-12-13.md`. We use dot products and
signed areas so that radial and coincident arms require no angle conventions.
-/

noncomputable section
namespace Esgk.ShellBalance

theorem cosine_mem {a r b : ℝ} (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b)
    (h1 : a ≤ r+b) (h2 : r ≤ a+b) (h3 : b ≤ a+r) :
    cosine a r b ∈ Set.Icc (-1 : ℝ) 1 := by
  have hd : 0 < 2*a*r := by positivity
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [sq_le_sq₀ hb (show 0 ≤ a+r by positivity) |>.2 h3]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private def dotAt (z p q : Point) : ℝ :=
  (p 0 - z 0) * (q 0 - z 0) + (p 1 - z 1) * (q 1 - z 1)

private def detAt (z p q : Point) : ℝ :=
  (p 0 - z 0) * (q 1 - z 1) - (p 1 - z 1) * (q 0 - z 0)

/-- The closed left half-plane of the oriented line from z toward o. -/
def side (o z p : Point) : Bool := decide (0 ≤ detAt z o p)

private theorem dist_sq_coords (p q : Point) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private theorem dot_dist (z p q : Point) :
    2 * dotAt z p q = dist z p ^ 2 + dist z q ^ 2 - dist p q ^ 2 := by
  simp only [dotAt, dist_sq_coords]
  ring

private theorem dot_det (o z p q : Point) :
    dotAt z o p * dotAt z o q + detAt z o p * detAt z o q =
      dist z o ^ 2 * dotAt z p q := by
  rw [dist_sq_coords]
  unfold dotAt detAt
  ring

private def transverse (o z p : Point) (s r : ℝ) : ℝ :=
  detAt z o p * s / (dist z o * r)

private theorem cosine_dot (o z p : Point) (s r : ℝ)
    (hs : 0 < s) (ho : 0 < dist z o) (hr : 0 < r) (hp : dist z p * s = r) :
    cosine (dist z o * s) r (dist p o * s) = dotAt z o p * s / (dist z o * r) := by
  unfold cosine
  rw [dist_comm p o]
  field_simp
  rw [← hp]
  linear_combination -(s ^ 2) * dot_dist z o p

private theorem arm_pair (o z p q : Point) (s r : ℝ)
    (hs : 0 < s) (ho : 0 < dist z o) (hr : 0 < r)
    (hp : dist z p * s = r) (hq : dist z q * s = r) :
    cosine (dist z o * s) r (dist p o * s) * cosine (dist z o * s) r (dist q o * s) +
      transverse o z p s r * transverse o z q s r = 1 - (dist p q * s)^2 / (2*r^2) := by
  rw [cosine_dot o z p s r hs ho hr hp, cosine_dot o z q s r hs ho hr hq]
  unfold transverse
  rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  have h : dotAt z o p * s * (dotAt z o q * s) + detAt z o p * s * (detAt z o q * s) =
      dist z o ^ 2 * dotAt z p q * s ^ 2 := by
    rw [← dot_det]
    ring
  rw [h]
  field_simp
  linear_combination s^2 * dot_dist z p q +
    (dist z p*s + r) * hp + (dist z q*s + r) * hq

private theorem separation_signed (x y u v : ℝ) (hu : 1 - x^2 = u^2) (hv : 1 - y^2 = v^2) :
    separation x y (decide (0 ≤ u) == decide (0 ≤ v)) = x*y + u*v := by
  unfold separation
  rw [hu, hv, ← mul_pow, Real.sqrt_sq_eq_abs]
  by_cases hu' : 0 ≤ u <;> by_cases hv' : 0 ≤ v
  · simp [hu', hv', abs_of_nonneg (mul_nonneg hu' hv')]
  · simp [hu', hv', abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu' (le_of_not_ge hv'))]
  · simp [hu', hv', abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu') hv')]
  · simp [hu', hv', abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (le_of_not_ge hu') (le_of_not_ge hv'))]

/-- The normalized squared chord joining two leaves of a common shell. -/
theorem arm_chord (o z p q : Point) (s r : ℝ) (hs : 0 < s) (hz : 0 < dist z o * s)
    (hr : 0 < r) (hp : dist z p * s = r) (hq : dist z q * s = r) :
    (dist p q * s)^2 = 2*r^2*(1 - separation (cosine (dist z o * s) r (dist p o * s))
      (cosine (dist z o * s) r (dist q o * s)) (side o z p == side o z q)) := by
  have ho := pos_of_mul_pos_left hz hs.le
  have hunit (t : Point) (ht : dist z t * s = r) :
      1 - cosine (dist z o * s) r (dist t o * s)^2 = transverse o z t s r ^ 2 := by
    have h := arm_pair o z t t s r hs ho hr ht ht
    simp at h
    linarith only [h]
  have hside (t : Point) : side o z t = decide (0 ≤ transverse o z t s r) := by
    simp only [side, transverse, le_div_iff₀ (mul_pos ho hr), zero_mul,
      mul_nonneg_iff_of_pos_right hs]
  rw [hside, hside, separation_signed _ _ _ _ (hunit p hp) (hunit q hq),
    arm_pair o z p q s r hs ho hr hp hq]
  field_simp
  ring

end Esgk.ShellBalance
