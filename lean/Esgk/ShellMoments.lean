/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic

/-! # Summing the weighted shell inequalities

Sections 1 and 3 of *A weighted count of equal-radius neighborhoods for Erdős 98*.
The centroid contribution to the second moment cancels only after summing over
centers. The deficit terms can be evaluated separately at each center.
-/

namespace Esgk.ShellBalance

open scoped BigOperators

variable {n : ℕ} {p : Config n}

private lemma palette_identity (hn : 0 < n) (hs : 0 < distanceAnnulusRadius p) :
    3 * (∑ r ∈ OrderedDistanceValues p, r ^ 2) - centroidSquaredMass p =
      (n : ℝ) * distanceAnnulusRadius p ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpos : 0 < distanceAnnulusRadiusSq p := Real.sqrt_pos.mp hs
  rw [distanceAnnulusRadius, Real.sq_sqrt hpos.le, distanceAnnulusRadiusSq,
    mul_div_cancel₀ _ hn']

private lemma normalized_deficit (hn : 0 < n) (hs : 0 < distanceAnnulusRadius p)
    (z : Fin n) :
    ∑ r ∈ OrderedDistanceValues p,
        (3 - ((DistanceOutNeighborsAtValue p z r).card : ℝ)) *
          (r / distanceAnnulusRadius p) ^ 2 =
      (n : ℝ) * (1 - (dist (p z) (configCentroid p) / distanceAnnulusRadius p) ^ 2) := by
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  rw [sum_weighted_distanceDegreeDeficit, sum_sqDistance_eq_centroid p hn]
  field_simp
  linarith only [palette_identity hn hs]

private lemma normalized_six_sub_degree (hn : 0 < n) (hs : 0 < distanceAnnulusRadius p)
    (z : Fin n) :
    ∑ r ∈ OrderedDistanceValues p,
        (6 - ((DistanceOutNeighborsAtValue p z r).card : ℝ)) *
          (r / distanceAnnulusRadius p) ^ 2 =
      (n : ℝ) + centroidSquaredMass p / distanceAnnulusRadius p ^ 2 +
        n * (1 - (dist (p z) (configCentroid p) / distanceAnnulusRadius p) ^ 2) := by
  have hpal : 3 * (∑ r ∈ OrderedDistanceValues p, (r / distanceAnnulusRadius p) ^ 2) =
      (n : ℝ) + centroidSquaredMass p / distanceAnnulusRadius p ^ 2 := by
    simp only [div_pow, ← Finset.sum_div]
    field_simp
    linarith only [palette_identity hn hs]
  rw [← hpal, ← normalized_deficit hn hs z, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- The center-dependent part of the term with constant coefficient M. -/
private noncomputable def correction (p : Config n) (z : Fin n) : ℝ :=
  (-6413896 / 100000000) *
    (n * (dist (p z) (configCentroid p) / distanceAnnulusRadius p) ^ 2 -
      centroidSquaredMass p / distanceAnnulusRadius p ^ 2)

private lemma sum_correction (p : Config n) : ∑ z, correction p z = 0 := by
  simp only [correction, div_pow, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, centroidSquaredMass]
  ring

private lemma cellCost_add_correction_le (hp : Function.Injective p) (hn : 0 < n)
    (hs : 0 < distanceAnnulusRadius p) (z : Fin n) (j : Fin 11)
    (hlower : (lowerEdgeRadius j.val : ℝ) / 90 ≤ dist (p z) (configCentroid p) / distanceAnnulusRadius p) :
    cellCost j n (NumDistances p) + correction p z ≤
      ∑ r ∈ OrderedDistanceValues p,
        moment j (dist (p z) (configCentroid p) / distanceAnnulusRadius p)
          (r / distanceAnnulusRadius p) ((DistanceOutNeighborsAtValue p z r).card : ℝ) := by
  have hH : rowH j ≤ 0 := by fin_cases j <;> norm_num [rowH]
  have hsq := pow_le_pow_left₀ (by positivity) hlower 2
  have hedge := mul_le_mul_of_nonpos_left (sub_le_sub_left hsq 1) hH
  have hdeg : (∑ r ∈ OrderedDistanceValues p,
      ((DistanceOutNeighborsAtValue p z r).card : ℝ)) = (n : ℝ) - 1 := by
    rw [← Nat.cast_sum, distanceDegreeProfile_sum_eq_pred p z, Nat.cast_sub (by omega)]
    norm_num
  rw [numDistances_eq_numDistancesOrdered_of_injective hp]
  simp only [moment, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hdeg, normalized_six_sub_degree hn hs z,
    normalized_deficit hn hs z, Finset.sum_const, nsmul_eq_mul]
  unfold cellCost correction NumDistancesOrdered
  linarith only [hedge]

/-- Transfer the local shell inequality and a nonnegative total charge to
the sum of the eleven cell prices, counting every radius even at empty shells. -/
theorem from_shells (hp : Function.Injective p) (hn : 2 ≤ n)
    (cell : Fin n → Fin 11) (P : Fin n → ℝ → ℝ)
    (hs : 0 < distanceAnnulusRadius p)
    (hlower : ∀ z, (lowerEdgeRadius (cell z).val : ℝ) / 90 ≤
      dist (p z) (configCentroid p) / distanceAnnulusRadius p)
    (hsum : 0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p, P z r)
    (hloc : ∀ z, ∀ r ∈ OrderedDistanceValues p,
      moment (cell z) (dist (p z) (configCentroid p) / distanceAnnulusRadius p)
        (r / distanceAnnulusRadius p) ((DistanceOutNeighborsAtValue p z r).card : ℝ) +
          P z r ≤ 1) :
    (∑ z, cellCost (cell z) (n : ℝ) (NumDistances p : ℝ)) ≤
      (n : ℝ) * (NumDistances p : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
    Finset.sum_le_sum (s := OrderedDistanceValues p) (hloc z)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hrows := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
    cellCost_add_correction_le hp (by omega) hs z (cell z) (hlower z)
  rw [Finset.sum_add_distrib, sum_correction, add_zero] at hrows
  apply hrows.trans
  rw [numDistances_eq_numDistancesOrdered_of_injective hp]
  exact (le_add_of_nonneg_right hsum).trans h

end Esgk.ShellBalance
