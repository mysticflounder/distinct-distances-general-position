/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

import Esgk.ApexPairCount
import Esgk.BisectorWitnessInjective
import Esgk.ShellBasic

/-!
# Summing the weighted shell charges

Sections 2–3 of *A weighted count of equal-radius neighborhoods for Erdős 98*.
We use ordered pairs throughout. The orientation of the two witnesses follows
the injection in `Esgk.KappaImageGap`.
-/

namespace Esgk.ShellBalance

open EuclideanGeometry Finset

variable {n : ℕ}

private lemma palette_mem (p : Config n) {a b : Fin n} (hne : a ≠ b) :
    dist (p a) (p b) ∈ OrderedDistanceValues p :=
  mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩, rfl⟩

/-- Each ordered arm occurs in exactly one shell. -/
private lemma sum_arms (p : Config n) (f : Fin n → Fin n → ℝ) :
    (∑ z, ∑ r ∈ OrderedDistanceValues p, ∑ a ∈ DistanceOutNeighborsAtValue p z r, f z a) =
      ∑ e ∈ (univ : Finset (Fin n)).offDiag, f e.1 e.2 := by
  have hoff : (univ : Finset (Fin n)).offDiag =
      univ.filter (fun e : Fin n × Fin n ↦ e.1 ≠ e.2) := by
    ext e
    simp
  rw [hoff, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro z _
  rw [← sum_filter]
  have maps : ∀ a ∈ univ.filter (fun a ↦ z ≠ a),
      dist (p z) (p a) ∈ OrderedDistanceValues p :=
    fun _ h ↦ palette_mem p (mem_filter.mp h).2
  simpa only [DistanceOutNeighborsAtValue, filter_filter] using
    sum_fiberwise_of_maps_to (g := fun a ↦ dist (p z) (p a)) maps (f z)

private lemma witness_ne {p : Config n} (hp : Function.Injective p) {a b z : Fin n}
    (hab : a ≠ b) (h : dist (p z) (p a) = dist (p z) (p b)) : z ≠ a := by
  rintro rfl
  rw [dist_self] at h
  exact hab (hp (dist_eq_zero.mp h.symm))

/-- A base occurs once for every witness on its bisector. -/
private lemma sum_bases {p : Config n} (hp : Function.Injective p) (f : Fin n → Fin n → ℝ) :
    (∑ z, ∑ r ∈ OrderedDistanceValues p,
      ∑ e ∈ (DistanceOutNeighborsAtValue p z r).offDiag, f e.1 e.2) =
      ∑ e ∈ (univ : Finset (Fin n)).offDiag,
        ((IndexedEquidistantWitnesses p e.1 e.2).card : ℝ) * f e.1 e.2 := by
  let E := (univ : Finset (Fin n)).offDiag
  let bases := fun z ↦ E.filter (fun e ↦ dist (p z) (p e.1) = dist (p z) (p e.2))
  have row (z : Fin n) :
      (∑ r ∈ OrderedDistanceValues p,
        ∑ e ∈ (DistanceOutNeighborsAtValue p z r).offDiag, f e.1 e.2) =
        ∑ e ∈ bases z, f e.1 e.2 := by
    have maps : ∀ e ∈ bases z, dist (p z) (p e.1) ∈ OrderedDistanceValues p := by
      intro e he
      obtain ⟨he, h⟩ := mem_filter.mp he
      exact palette_mem p (witness_ne hp (mem_offDiag.mp he).2.2 h)
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to
      (g := fun e : Fin n × Fin n ↦ dist (p z) (p e.1)) maps (fun e ↦ f e.1 e.2))
    refine sum_congr rfl fun r _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp only [bases, E, mem_filter, mem_offDiag, DistanceOutNeighborsAtValue, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h₁⟩, ⟨_, h₂⟩, hne⟩
      exact ⟨⟨hne, h₁.trans h₂.symm⟩, h₁⟩
    · rintro ⟨⟨hne, h⟩, hr⟩
      exact ⟨⟨witness_ne hp hne h, hr⟩, ⟨witness_ne hp hne.symm h.symm, h.symm.trans hr⟩, hne⟩
  simp_rw [row, bases, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl


/-- Order the witnesses in the same direction as the base. -/
private lemma oriented_pair (p : Config n) (e : Fin n × Fin n) :
    ∃ w : Fin n × Fin n, (IndexedEquidistantWitnesses p e.1 e.2).card = 2 →
      w.1 ≠ w.2 ∧ (e.1 < e.2 ↔ w.1 < w.2) ∧
      dist (p w.1) (p e.1) = dist (p w.1) (p e.2) ∧
      dist (p w.2) (p e.1) = dist (p w.2) (p e.2) := by
  by_cases h : (IndexedEquidistantWitnesses p e.1 e.2).card = 2
  · obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp h
    have hu : dist (p u) (p e.1) = dist (p u) (p e.2) := by
      have hu : u ∈ IndexedEquidistantWitnesses p e.1 e.2 := by simp [hpair]
      exact (mem_filter.mp hu).2
    have hv : dist (p v) (p e.1) = dist (p v) (p e.2) := by
      have hv : v ∈ IndexedEquidistantWitnesses p e.1 e.2 := by simp [hpair]
      exact (mem_filter.mp hv).2
    by_cases hor : (e.1 < e.2 ↔ u < v)
    · exact ⟨(u, v), fun _ ↦ ⟨huv, hor, hu, hv⟩⟩
    · refine ⟨(v, u), fun _ ↦ ⟨huv.symm, ?_, hv, hu⟩⟩
      change e.1 < e.2 ↔ v < u
      have hlt : v < u ↔ ¬u < v :=
        ⟨fun h ↦ not_lt.mpr h.le, fun h ↦ lt_of_le_of_ne (not_lt.mp h) huv.symm⟩
      rw [hlt]
      tauto
  · exact ⟨e, fun h' ↦ (h h').elim⟩

private lemma ordered_pair_balance {n : ℕ} {p : Config n}
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (W H L : Fin n → Fin n → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hW : ∀ a b, 0 ≤ W a b)
    (hH : ∀ a b, 0 ≤ H a b) (hL : ∀ a b, L a b ≤ Y)
    (matchHL : ∀ a b u v, a ≠ b → u ≠ v →
      dist (p u) (p a) = dist (p u) (p b) →
      dist (p v) (p a) = dist (p v) (p b) → H a b = L u v) :
    0 ≤ ∑ e ∈ (univ : Finset (Fin n)).offDiag,
      (2 * (W e.1 e.2 + H e.1 e.2 - L e.1 e.2) -
        ((IndexedEquidistantWitnesses p e.1 e.2).card : ℝ) * W e.1 e.2 +
        2 * Y * (2 - ((IndexedEquidistantWitnesses p e.1 e.2).card : ℝ))) := by
  let E := (univ : Finset (Fin n)).offDiag
  let D := E.filter (fun e ↦ (IndexedEquidistantWitnesses p e.1 e.2).card = 2)
  choose κ hw using oriented_pair p
  have edge {e : Fin n × Fin n} (he : e ∈ D) : e.1 ≠ e.2 :=
    (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have mem (a : Fin n) : p a ∈ Config.toFinset p := mem_image.mpr ⟨a, mem_univ _, rfl⟩
  refine pair_balance E D κ (fun e ↦ (IndexedEquidistantWitnesses p e.1 e.2).card)
    (fun e ↦ H e.1 e.2) (fun e ↦ L e.1 e.2) (fun e ↦ W e.1 e.2) Y
    (filter_subset _ _) ?_ ?_ ?_ ?_ ?_ hY (fun _ _ ↦ hH _ _)
    (fun _ _ ↦ hL _ _) (fun _ _ ↦ hW _ _)
  · intro e he
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (hw e (mem_filter.mp he).2).1⟩
  · intro e he e' he' hκ
    obtain ⟨hne, hor, ha, hb⟩ := hw e (mem_filter.mp he).2
    obtain ⟨_, hor', ha', hb'⟩ := hw e' (mem_filter.mp he').2
    rw [← hκ] at hor' ha' hb'
    rcases eq_or_swap_of_common_bisector_points hgp (mem e.1) (mem e.2)
        (mem e'.1) (mem e'.2) (hp.ne (edge he)) (hp.ne (edge he')) (hp.ne hne)
        ha hb ha' hb' with h | h
    · exact Prod.ext (hp h.1) (hp h.2)
    · exfalso
      rw [← hp h.1, ← hp h.2] at hor'
      rcases lt_or_gt_of_ne (edge he) with hlt | hgt
      · exact lt_asymm hlt (hor'.mpr (hor.mp hlt))
      · exact lt_asymm hgt (hor.mpr (hor'.mp hgt))
  · intro e he
    obtain ⟨hne, _, ha, hb⟩ := hw e (mem_filter.mp he).2
    exact matchHL _ _ _ _ (edge he) hne ha hb
  · intro e he
    exact_mod_cast (mem_filter.mp he).2
  · intro e he hd
    have hne : (IndexedEquidistantWitnesses p e.1 e.2).card ≠ 2 :=
      fun h ↦ hd (mem_filter.mpr ⟨he, h⟩)
    have hle := indexedEquidistantWitnesses_card_le_two_of_nonTrilinear hp hgp.1
      (mem_offDiag.mp he).2.2
    exact_mod_cast (show (IndexedEquidistantWitnesses p e.1 e.2).card ≤ 1 by omega)

private lemma sum_antisymm (F : Fin n → Fin n → ℝ) (hF : ∀ a b, F a b = -F b a) :
    ∑ e ∈ (univ : Finset (Fin n)).offDiag, F e.1 e.2 = 0 := by
  let E := (univ : Finset (Fin n)).offDiag
  have swap {e : Fin n × Fin n} (he : e ∈ E) : e.swap ∈ E :=
    mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp he).2.2.symm⟩
  have h : ∑ e ∈ E, F e.1 e.2 = -(∑ e ∈ E, F e.1 e.2) := by
    rw [← sum_neg_distrib]
    exact sum_bij (fun e _ ↦ e.swap) (fun _ he ↦ swap he)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun e he ↦ ⟨e.swap, swap he, rfl⟩) (fun e _ ↦ hF _ _)
  change ∑ e ∈ E, F e.1 e.2 = 0
  linarith


private lemma double_charge (W F H L : Fin n → Fin n → ℝ) (Y : ℝ)
    (z : Fin n) (s : Finset (Fin n)) :
    2 * charge W F H L Y z s =
      (∑ a ∈ s, (2 * (W z a + F z a + H z a - L z a) + 4 * Y)) -
        ∑ e ∈ s.offDiag, (W e.1 e.2 + 2 * Y) := by
  have hcard : s.card ≤ s.card * s.card := Nat.le_mul_self _
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    offDiag_card, Nat.cast_sub hcard, Nat.cast_mul]
  ring

/-- The sum of all shell charges is nonnegative. The two orders of each
base share its weight, so this argument requires no symmetry of `W`. -/
theorem sum_charge_nonneg {n : ℕ} {p : Config n}
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (W F H L : Fin n → Fin n → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hW : ∀ a b, 0 ≤ W a b) (hF : ∀ a b, F a b = -F b a)
    (hH : ∀ a b, 0 ≤ H a b) (hL : ∀ a b, L a b ≤ Y)
    (matchHL : ∀ a b u v, a ≠ b → u ≠ v →
      dist (p u) (p a) = dist (p u) (p b) →
      dist (p v) (p a) = dist (p v) (p b) → H a b = L u v) :
    0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p,
      charge W F H L Y z (DistanceOutNeighborsAtValue p z r) := by
  suffices h : 0 ≤ 2 * (∑ z, ∑ r ∈ OrderedDistanceValues p,
      charge W F H L Y z (DistanceOutNeighborsAtValue p z r)) by linarith
  simp_rw [mul_sum, double_charge, sum_sub_distrib]
  rw [sum_arms p (fun z a ↦ 2 * (W z a + F z a + H z a - L z a) + 4 * Y),
    sum_bases hp (fun a b ↦ W a b + 2 * Y), ← sum_sub_distrib]
  have bound := ordered_pair_balance hp hgp W H L Y hY hW hH hL matchHL
  have hFsum := sum_antisymm F hF
  have h := add_nonneg bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hFsum.ge)
  rw [mul_sum, ← sum_add_distrib] at h
  refine le_trans h (sum_le_sum ?_)
  intro e _
  exact le_of_eq (by ring)

end Esgk.ShellBalance
