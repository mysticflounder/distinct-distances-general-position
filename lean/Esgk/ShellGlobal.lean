/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/

import Esgk.ShellPrices
import Esgk.ShellMatch
import Esgk.ShellCharge

/-!
# Global balance for the tabulated shell prices

The table checks give symmetric base weights, antisymmetric flow after
subtracting one, and an upper bound for the supporting-line offset price.
The offset identity then matches prices on each pair of bisector witnesses.
-/

namespace Esgk.ShellBalance

open EuclideanGeometry

variable {n : ℕ} {w : Weights}

private lemma bin_lt (p : Config n) (o : Point) (s : ℝ) (a : Fin n) :
    binOf p o s a < 11 := (cellOf (rad p o s a)).isLt

private lemma len_swap (p : Config n) (s : ℝ) (a b : Fin n) :
    len p s b a = len p s a b := by
  unfold len
  rw [dist_comm (p b)]

theorem priceW_symm (ok : weightsOK w = true) (p : Config n) (o : Point) (s : ℝ)
    (a b : Fin n) : priceW w p o s a b = priceW w p o s b a := by
  unfold priceW
  rw [len_swap p s a b, weight_symm ok (bin_lt p o s a) (bin_lt p o s b) (lb_lt (len p s a b))]

private lemma priceF_antisymm (ok : weightsOK w = true) (p : Config n) (o : Point) (s : ℝ)
    (a b : Fin n) : priceF w p o s a b = -priceF w p o s b a := by
  have h : (w.f (binOf p o s a) (binOf p o s b) (lb (len p s a b)) : ℝ) +
      (w.f (binOf p o s b) (binOf p o s a) (lb (len p s a b)) : ℝ) = 200000000 := by
    exact_mod_cast flow_symm ok (bin_lt p o s a) (bin_lt p o s b) (lb_lt (len p s a b))
  unfold priceF
  rw [len_swap p s a b]
  linarith only [h]

/-- On a configuration in general position the total tabulated charge is
nonnegative for every origin and positive scale. -/
theorem price_sum {n : ℕ} {p : Config n} {w : Weights}
    (ok : weightsOK w = true) (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (o : Point) (s : ℝ) (hs : 0 < s) :
    0 ≤ ∑ z, ∑ r ∈ OrderedDistanceValues p, price w p o s z r := by
  refine sum_charge_nonneg hp hgp (priceW w p o s) (priceF w p o s)
    (priceH w p o s) (priceL w p o s) (priceY w) ?_ ?_ (priceF_antisymm ok p o s) ?_ ?_ ?_
  · unfold priceY
    positivity
  · intro a b
    unfold priceW
    positivity
  · intro a b
    unfold priceH
    positivity
  · intro a b
    unfold priceL priceY
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (y_cap ok _)) (by norm_num)
  · intro a b u v hab huv hu hv
    unfold priceH priceL rad len
    rw [bis_eq_line o _ _ _ _ s hs (hp.ne hab) (hp.ne huv) hu hv]

end Esgk.ShellBalance
