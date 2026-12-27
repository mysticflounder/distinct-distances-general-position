/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ThinAnnulus

/-!
# A diameter endpoint with an unfilled distance class

In the plane, three diameter neighbors force the middle neighbor to have
diameter degree one. An endpoint of degree at most two improves the bound
on the maximum distance, which in turn sharpens the centroid estimate.
-/
namespace Esgk.ShellBalance

open EuclideanGeometry
open scoped RealInnerProductSpace

variable {n : ℕ} {p : Config n}

/-- The two-dimensional Gram identity, projected onto an arbitrary vector. -/
private lemma planar_identity (a b c z : Point) :
    (⟪a,a⟫ * ⟪c,c⟫ - ⟪a,c⟫ ^ 2) * ⟪z,b⟫ =
    (⟪c,c⟫ * ⟪a,b⟫ - ⟪a,c⟫ * ⟪b,c⟫) * ⟪z,a⟫ +
    (⟪a,a⟫ * ⟪b,c⟫ - ⟪a,c⟫ * ⟪a,b⟫) * ⟪z,c⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

private lemma middle_point {a b c z : Point} {R : ℝ}
    (hR : 0 < R)
    (ha : ‖a‖ ^ 2 = R) (hb : ‖b‖ ^ 2 = R) (hc : ‖c‖ ^ 2 = R)
    (hab : 0 < ‖a - b‖ ^ 2) (hbc : 0 < ‖b - c‖ ^ 2)
    (h₁ : ‖a - b‖ ^ 2 ≤ ‖a - c‖ ^ 2) (h₂ : ‖b - c‖ ^ 2 ≤ ‖a - c‖ ^ 2)
    (h₃ : ‖a - c‖ ^ 2 ≤ R)
    (hza : ‖z - a‖ ^ 2 ≤ R) (hzb : ‖z - b‖ ^ 2 = R)
    (hzc : ‖z - c‖ ^ 2 ≤ R) : z = 0 := by
  rw [norm_sub_sq_real] at hab hbc h₃ hza hzb hzc
  rw [norm_sub_sq_real, norm_sub_sq_real] at h₁ h₂
  have hf : ⟪a,b⟫ < R := by linarith
  have hg : ⟪b,c⟫ < R := by linarith
  have hh : 0 < ⟪a,c⟫ := by linarith
  let A := R * ⟪a,b⟫ - ⟪a,c⟫ * ⟪b,c⟫
  let C := R * ⟪b,c⟫ - ⟪a,c⟫ * ⟪a,b⟫
  let E := R * R - ⟪a,c⟫ ^ 2
  have hA : 0 < A := by
    unfold A
    linarith only [mul_lt_mul_of_pos_left hg hh, mul_le_mul_of_nonneg_left
      (show ⟪a,c⟫ ≤ ⟪a,b⟫ by linarith) hR.le]
  have hC : 0 < C := by
    unfold C
    linarith only [mul_lt_mul_of_pos_left hf hh, mul_le_mul_of_nonneg_left
      (show ⟪a,c⟫ ≤ ⟪b,c⟫ by linarith) hR.le]
  have key (w : Point) : E * ⟪w,b⟫ = A * ⟪w,a⟫ + C * ⟪w,c⟫ := by
    simpa only [real_inner_self_eq_norm_sq, ha, hc] using planar_identity a b c w
  have hE : E < A + C := by
    have eq := key b
    rw [real_inner_self_eq_norm_sq, hb, real_inner_comm a b] at eq
    apply lt_of_mul_lt_mul_right _ hR.le
    linarith only [eq, mul_lt_mul_of_pos_left hf hA, mul_lt_mul_of_pos_left hg hC]
  by_contra hz
  have hz' : 0 < ‖z‖ ^ 2 := by exact pow_pos (norm_pos_iff.mpr hz) _
  have za : ‖z‖ ^ 2 ≤ 2 * ⟪z,a⟫ := by linarith
  have zb : ‖z‖ ^ 2 = 2 * ⟪z,b⟫ := by linarith
  have zc : ‖z‖ ^ 2 ≤ 2 * ⟪z,c⟫ := by linarith
  linarith only [key z, mul_lt_mul_of_pos_right hE hz', mul_le_mul_of_nonneg_left za hA.le,
    mul_le_mul_of_nonneg_left zc hC.le, congrArg (E * ·) zb]

/-- If a diameter endpoint has three neighbors, the middle neighbor
on its arc has only one diameter neighbor. -/
private lemma sparse_endpoint (hp : Function.Injective p)
    {r : ℝ} (hr : 0 < r) (hmax : ∀ i j, dist (p i) (p j) ≤ r)
    {x y : Fin n} (hxy : dist (p x) (p y) = r) :
    ∃ i j, dist (p i) (p j) = r ∧ (DistanceOutNeighborsAtValue p i r).card ≤ 2 := by
  by_cases small : (DistanceOutNeighborsAtValue p x r).card ≤ 2
  · exact ⟨x, y, hxy, small⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (lt_of_not_ge small)
  let f (i : Fin n) := p i - p x
  have norm_dist (i j : Fin n) : ‖f i - f j‖ = dist (p i) (p j) := by
    rw [dist_eq_norm]
    simp [f]
  have eq (i : Fin n) (hi : i ∈ DistanceOutNeighborsAtValue p x r) : ‖f i‖ ^ 2 = r ^ 2 := by
    rw [show ‖f i‖ = dist (p i) (p x) from (dist_eq_norm _ _).symm, dist_comm,
      (Finset.mem_filter.mp hi).2.2]
  have pos (i j : Fin n) (h : i ≠ j) : 0 < ‖f i - f j‖ ^ 2 := by
    rw [norm_dist]
    exact pow_pos (dist_pos.mpr (hp.ne h)) _
  have bd (i j : Fin n) : ‖f i - f j‖ ^ 2 ≤ r ^ 2 := by
    rw [norm_dist]
    exact pow_le_pow_left₀ dist_nonneg (hmax i j) _
  have pick (i j k : Fin n)
      (hi : i ∈ DistanceOutNeighborsAtValue p x r)
      (hj : j ∈ DistanceOutNeighborsAtValue p x r)
      (hk : k ∈ DistanceOutNeighborsAtValue p x r)
      (hij : i ≠ j) (hjk : j ≠ k)
      (h₁ : ‖f i - f j‖ ^ 2 ≤ ‖f i - f k‖ ^ 2)
      (h₂ : ‖f j - f k‖ ^ 2 ≤ ‖f i - f k‖ ^ 2) :
      ∃ i j, dist (p i) (p j) = r ∧ (DistanceOutNeighborsAtValue p i r).card ≤ 2 := by
    refine ⟨j, x, (dist_comm _ _).trans (Finset.mem_filter.mp hj).2.2, ?_⟩
    have uniq (z : Fin n) (hz : z ∈ DistanceOutNeighborsAtValue p j r) : z = x := by
      have hzb : ‖f z - f j‖ ^ 2 = r ^ 2 := by
        rw [norm_dist, dist_comm, (Finset.mem_filter.mp hz).2.2]
      exact hp (sub_eq_zero.mp (middle_point (pow_pos hr _) (eq i hi) (eq j hj) (eq k hk)
        (pos i j hij) (pos j k hjk) h₁ h₂ (bd i k) (bd z i) hzb (bd z k)))
    exact le_trans (Finset.card_le_one.mpr fun u hu v hv ↦
      (uniq u hu).trans (uniq v hv).symm) (by decide)
  have hba := norm_sub_rev (f a) (f b)
  have hcb := norm_sub_rev (f b) (f c)
  by_cases h₁ : ‖f a - f b‖ ^ 2 ≤ ‖f a - f c‖ ^ 2
  · by_cases h₂ : ‖f b - f c‖ ^ 2 ≤ ‖f a - f c‖ ^ 2
    · exact pick a b c ha hb hc hab hbc h₁ h₂
    · exact pick b a c hb ha hc hab.symm hac (by rw [← hba]; linarith) (by linarith)
  · by_cases h₂ : ‖f b - f c‖ ^ 2 ≤ ‖f a - f b‖ ^ 2
    · exact pick a c b ha hc hb hac hbc.symm (by linarith) (by rw [← hcb]; exact h₂)
    · exact pick b a c hb ha hc hab.symm hac (by rw [← hba]; linarith) (by linarith)

private lemma radius_mass (hn : 0 < n) (p : Config n) :
    (n : ℝ) * distanceAnnulusRadiusSq p =
      3 * (∑ t ∈ OrderedDistanceValues p, t ^ 2) - centroidSquaredMass p := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold distanceAnnulusRadiusSq
  field_simp

/-- A missing slot on a diameter shell forces one endpoint inwards.
The triangle inequality then tightens the bound for every palette value. -/
theorem palette_diameter_bound (hp : Function.Injective p) (hn : 0 < n)
    (hcap : ∀ i r, (DistanceOutNeighborsAtValue p i r).card ≤ 3)
    {r : ℝ} (hr : r ∈ OrderedDistanceValues p) :
    r ≤ 2 * n * distanceAnnulusRadius p / ((n : ℝ) + 1) := by
  obtain ⟨δ, hδ, hmax⟩ := Finset.exists_max_image (OrderedDistanceValues p)
    (fun t ↦ t) ⟨r, hr⟩
  obtain ⟨⟨x, y⟩, hxy, hd⟩ := Finset.mem_image.mp hδ
  change dist (p x) (p y) = δ at hd
  have hpos : 0 < δ := hd ▸ dist_pos.mpr (hp.ne (Finset.mem_filter.mp hxy).2)
  have hbd (i j : Fin n) : dist (p i) (p j) ≤ δ := by
    by_cases hij : i = j
    · simpa [hij] using hpos.le
    apply hmax
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
      ⟨by simp, hij⟩, rfl⟩
  obtain ⟨i, j, hij, hi⟩ := sparse_endpoint hp hpos hbd hd
  have hsum : δ ^ 2 ≤ ∑ t ∈ OrderedDistanceValues p,
      (3 - ((DistanceOutNeighborsAtValue p i t).card : ℝ)) * t ^ 2 := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun t ↦
      (3 - ((DistanceOutNeighborsAtValue p i t).card : ℝ)) * t ^ 2) ?_ hδ)
    · apply le_mul_of_one_le_left (sq_nonneg δ)
      have hi' : ((DistanceOutNeighborsAtValue p i δ).card : ℝ) ≤ 2 := by exact_mod_cast hi
      linarith only [hi']
    · intro t _
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hcap i t)) (sq_nonneg t)
  rw [sum_weighted_distanceDegreeDeficit, sum_sqDistance_eq_centroid p hn] at hsum
  obtain ⟨hρ, hsq, hu⟩ := distanceAnnulusRadius_bounds hn hcap
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans (hmax r hr)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  rcases le_total δ (distanceAnnulusRadius p) with h | h
  · exact (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ n + 1)).trans
      (by linarith only [mul_le_mul_of_nonneg_right hnR hρ])
  have ht := dist_triangle (p i) (configCentroid p) (p j)
  rw [hij, dist_comm (configCentroid p) (p j)] at ht
  have hlow : δ - distanceAnnulusRadius p ≤ dist (p i) (configCentroid p) :=
    by linarith only [ht, hu j]
  have key := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h) hlow 2)
    (show (0 : ℝ) ≤ n by positivity)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [key, hsum, radius_mass hn p, congrArg ((n : ℝ) * ·) hsq]

/-- Diameter control admits an additive loss of 1/4 at the 2/3 cutoff. -/
theorem scaled_annulus_diameter (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n)
    (hD : (NumDistances p : ℝ) ≤ 41 / 108 * (n : ℝ) - 1 / 4) :
    ∀ z, dist (p z) (configCentroid p) * (90 / distanceAnnulusRadius p) ∈
      Set.Icc (60 : ℝ) 90 := by
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hcap := distanceOutNeighborsAtValue_card_le_three_of_noFourCocircular hp hgp.2
  have hρ := distanceAnnulusRadius_pos hp hn hcap
  obtain ⟨_, hsq, hu⟩ := distanceAnnulusRadius_bounds hn' hcap
  rw [numDistances_eq_numDistancesOrdered_of_injective hp] at hD
  have hq : 3 * (NumDistancesOrdered p : ℝ) - (n : ℝ) + 1 ≤
      5 / 36 * (n : ℝ) + 1 / 4 := by linarith only [hD]
  let B := (2 * (n : ℝ) * distanceAnnulusRadius p / ((n : ℝ) + 1)) ^ 2
  have hpal (r : ℝ) (hr : r ∈ OrderedDistanceValues p) : r ^ 2 ≤ B := by
    have hr' : 0 ≤ r := by
      obtain ⟨⟨i, j⟩, _, h⟩ := Finset.mem_image.mp hr
      exact h ▸ dist_nonneg
    exact pow_le_pow_left₀ hr' (palette_diameter_bound hp hn' hcap hr) _
  have hbound : (5 / 36 * (n : ℝ) + 1 / 4) * B ≤
      5 / 9 * n * distanceAnnulusRadiusSq p := by
    rw [← hsq]
    unfold B
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hcoeff : (5 / 36 * (n : ℝ) + 1 / 4) * 4 * n ≤
        5 / 9 * ((n : ℝ) + 1) ^ 2 := by linarith only [hnR]
    linarith only [mul_le_mul_of_nonneg_right hcoeff (show
      0 ≤ (n : ℝ) * distanceAnnulusRadius p ^ 2 by positivity)]
  intro z
  have hdef := (weighted_distanceDegreeDeficit_le hn' hcap (sq_nonneg _) hpal hq z).trans hbound
  rw [sum_weighted_distanceDegreeDeficit, sum_sqDistance_eq_centroid p hn'] at hdef
  have hl : 2 / 3 * distanceAnnulusRadius p ≤ dist (p z) (configCentroid p) := by
    refine (abs_le_of_sq_le_sq' ?_ dist_nonneg).2
    rw [mul_pow, hsq]
    apply le_of_mul_le_mul_left _ hnR
    linarith only [hdef, radius_mass hn' p]
  rw [Set.mem_Icc, ← mul_div_assoc, le_div_iff₀ hρ, div_le_iff₀ hρ]
  constructor <;> linarith only [hl, hu z]

end Esgk.ShellBalance
