/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

import Esgk.ShellBasic
import Esgk.ShellMoments
import Esgk.ShellDiameter

namespace Esgk.ShellBalance

open EuclideanGeometry

/-- A counterexample lies in the annulus where the shell inequalities apply. -/
theorem finish {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n)
    (inner : ∀ (s : ℝ), 0 < s → s = 90 / distanceAnnulusRadius p →
      (∀ z, dist (p z) (configCentroid p) * s ∈ Set.Icc (innerEdgeRadius : ℝ) 90) →
      ∃ (cell : Fin n → Fin 11) (P : Fin n → ℝ → ℝ),
        (∀ z, (lowerEdgeRadius (cell z).val : ℝ) / 90 ≤
          dist (p z) (configCentroid p) / distanceAnnulusRadius p) ∧
        (0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p, P z r) ∧
        (∀ z, ∀ r ∈ OrderedDistanceValues p,
          moment (cell z) (dist (p z) (configCentroid p) / distanceAnnulusRadius p)
            (r / distanceAnnulusRadius p) ((DistanceOutNeighborsAtValue p z r).card : ℝ) +
              P z r ≤ 1)) :
    41 / 108 * (n : ℝ) - 3 / 10 < (NumDistances p : ℝ) := by
  by_contra! hD
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ann := scaled_annulus_diameter hp hgp hn (by linarith only [hD, hn'])
  have hρ := distanceAnnulusRadius_pos hp hn
    (distanceOutNeighborsAtValue_card_le_three_of_noFourCocircular hp hgp.2)
  obtain ⟨cell, P, hl, hsum, hloc⟩ := inner _ (div_pos (by norm_num) hρ) rfl ann
  have h := finite_bound hn cell (from_shells hp hn cell P hρ hl hsum hloc)
  exact (not_lt.mpr hD) (round_bound (integral_bound (D := NumDistances p) h))

end Esgk.ShellBalance
