/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBound
import Esgk.ShellCertificate

/-!
# Distinct distances from weighted equal-radius shells

The certificate in `data/certificates/shell-bound-refined.json` supplies
one choice of weights. The checked Lean terms in ShellCertificate discharge
the finite hypotheses of ShellBound. See the proof and independent audit in
`docs/formalization/shell-bound-refined.md`.
-/

namespace Esgk

open EuclideanGeometry ShellBalance

variable {n : ℕ} {p : Config n}

/-- Uniform slope and finite threshold from the refined radial grid. -/
theorem numDistances_refined_shell_bounds (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    41 / 108 * (n : ℝ) - 3 / 10 < (NumDistances p : ℝ) ∧
    (64 < n → 3 / 8 * (n : ℝ) < (NumDistances p : ℝ)) := by
  have h := shellWeights_valid.distance_bound hp hgp hn
  refine ⟨h, fun hlarge => ?_⟩
  have ht : 3 * (n : ℝ) < 8 * (NumDistances p : ℝ) := by
    exact_mod_cast three_eighths hlarge h
  linarith only [ht]

/-- The refined shell estimate for a finite planar point set. -/
theorem distinctDistances_refined_shell_bounds (S : Finset Point) (hgp : InGeneralPosition S)
    (hn : 2 ≤ S.card) :
    41 / 108 * (S.card : ℝ) - 3 / 10 < (distinctDistances S : ℝ) ∧
    (64 < S.card → 3 / 8 * (S.card : ℝ) < (distinctDistances S : ℝ)) := by
  let p : Config S.card := fun i => (S.equivFin.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp S.equivFin.symm.injective
  have he : Config.toFinset p = S := by
    ext x
    rw [Config.toFinset, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (S.equivFin.symm i).property
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, Finset.mem_univ _, by simp [p]⟩
  have hg : InGeneralPosition (Config.toFinset p) := he.symm ▸ hgp
  have h := numDistances_refined_shell_bounds hp hg hn
  rwa [NumDistances, he] at h

/-- Every smaller fixed coefficient eventually holds uniformly. -/
theorem eventually_numDistances_gt_linear_of_lt_refined_shell_bound {A : ℝ}
    (hA : A < 41 / 108) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : Config n, Function.Injective p →
      InGeneralPosition (Config.toFinset p) → A * (n : ℝ) < (NumDistances p : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 10 : ℝ) / (41 / 108 - A))
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 2] with n hNn hn
  intro p hp hgp
  have ht := (div_lt_iff₀ (sub_pos.mpr hA)).mp
    (lt_of_lt_of_le hN (Nat.cast_le.mpr hNn))
  linarith [(numDistances_refined_shell_bounds hp hgp hn).1]

/-- The refined bound on the integer scale of the distance count. -/
theorem distinctDistances_refined_shell_integer (S : Finset Point) (hgp : InGeneralPosition S)
    (hn : 2 ≤ S.card) :
    41 * S.card ≤ 108 * distinctDistances S + 32 := by
  have h := (distinctDistances_refined_shell_bounds S hgp hn).1
  apply integral_bound
  linarith only [h]

/-- Uniform slope and finite threshold from the widened radial grid. -/
theorem numDistances_wide_shell_bounds (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    2291 / 6075 * (n : ℝ) - 1 / 3 < (NumDistances p : ℝ) ∧
    (136 < n → 3 / 8 * (n : ℝ) < (NumDistances p : ℝ)) := by
  have h := numDistances_refined_shell_bounds hp hgp hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith only [h.1, hn'], fun hlarge => h.2 (by omega)⟩

/-- The widened shell estimate for a finite planar point set. -/
theorem distinctDistances_wide_shell_bounds (S : Finset Point) (hgp : InGeneralPosition S)
    (hn : 2 ≤ S.card) :
    2291 / 6075 * (S.card : ℝ) - 1 / 3 < (distinctDistances S : ℝ) ∧
    (136 < S.card → 3 / 8 * (S.card : ℝ) < (distinctDistances S : ℝ)) := by
  let p : Config S.card := fun i => (S.equivFin.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp S.equivFin.symm.injective
  have he : Config.toFinset p = S := by
    ext x
    rw [Config.toFinset, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (S.equivFin.symm i).property
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, Finset.mem_univ _, by simp [p]⟩
  have hg : InGeneralPosition (Config.toFinset p) := he.symm ▸ hgp
  have h := numDistances_wide_shell_bounds hp hg hn
  rwa [NumDistances, he] at h

/-- Every smaller fixed coefficient eventually holds uniformly. -/
theorem eventually_numDistances_gt_linear_of_lt_wide_shell_bound {A : ℝ}
    (hA : A < 2291 / 6075) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : Config n, Function.Injective p →
      InGeneralPosition (Config.toFinset p) → A * (n : ℝ) < (NumDistances p : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1/3 : ℝ) / (2291 / 6075 - A))
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 2] with n hNn hn
  intro p hp hgp
  have ht := (div_lt_iff₀ (sub_pos.mpr hA)).mp
    (lt_of_lt_of_le hN (Nat.cast_le.mpr hNn))
  linarith [(numDistances_wide_shell_bounds hp hgp hn).1]

/-- Earlier bounds, retained for users of the original certificate. -/
theorem numDistances_shell_bounds (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (NumDistances p : ℝ) ∧
    (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < (NumDistances p : ℝ)) := by
  have h := (numDistances_wide_shell_bounds hp hgp hn).1
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · linarith only [h, hn']
  · intro hl
    linarith only [h, hl]

/-- The strict all-size estimate for an indexed configuration. -/
theorem numDistances_gt_shell_bound (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (NumDistances p : ℝ) :=
  (numDistances_shell_bounds hp hgp hn).1

/-- Strict gain above three eighths for every size greater than 600. -/
theorem numDistances_gt_three_eighths (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 600 < n) :
    3 / 8 * (n : ℝ) < (NumDistances p : ℝ) := by
  exact (numDistances_wide_shell_bounds hp hgp (by omega)).2 (by omega)

/-- Every smaller fixed coefficient eventually holds uniformly. -/
theorem eventually_numDistances_gt_linear_of_lt_shell_bound {A : ℝ}
    (hA : A < 37542601 / 100000000) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : Config n, Function.Injective p →
      InGeneralPosition (Config.toFinset p) → A * (n : ℝ) < (NumDistances p : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1/3 : ℝ) / (37542601 / 100000000 - A))
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 2] with n hNn hn
  intro p hp hgp
  have ht := (div_lt_iff₀ (sub_pos.mpr hA)).mp
    (lt_of_lt_of_le hN (Nat.cast_le.mpr hNn))
  linarith [numDistances_gt_shell_bound hp hgp hn]

/-- Finite-set version of the three bounds, with no choice of enumeration in
the statement. -/
theorem distinctDistances_shell_bounds (S : Finset Point) (hgp : InGeneralPosition S)
    (hn : 2 ≤ S.card) :
    37542601 / 100000000 * (S.card : ℝ) - 1 / 3 < (distinctDistances S : ℝ) ∧
    (600 < S.card → 3 / 8 * (S.card : ℝ) < (distinctDistances S : ℝ)) ∧
    (608 ≤ S.card → 3 / 8 * (S.card : ℝ) + (S.card - 608 : ℝ) / 2350 <
      (distinctDistances S : ℝ)) := by
  have h := distinctDistances_wide_shell_bounds S hgp hn
  have hn' : 2 ≤ (S.card : ℝ) := by exact_mod_cast hn
  refine ⟨?_, fun h600 => h.2 (by omega), ?_⟩
  · linarith only [h.1, hn']
  · intro h608
    have h608' : (608 : ℝ) ≤ S.card := by exact_mod_cast h608
    linarith only [h.1, h608']

end Esgk
