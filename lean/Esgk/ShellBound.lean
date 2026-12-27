/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellGlobal
import Esgk.ShellLocal
import Esgk.ShellFinish

/-!
# From checked shell prices to a bound for a planar configuration

The shell inequalities use lengths in units of one ninetieth of the palette
radius. The summation lemmas use the palette radius itself as their unit.
The same scale is used at all centers, including for the two offset prices.
The first nine cells have width three. The last two are [87, 89] and [89, 90].
-/
namespace Esgk.ShellBalance

open EuclideanGeometry

theorem Valid.distance_bound {w : Weights} (hw : Valid w)
    {n : ℕ} {p : Config n} (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    41 / 108 * (n : ℝ) - 3 / 10 < (NumDistances p : ℝ) := by
  apply finish hp hgp hn
  intro s hs he ann
  let o := configCentroid p
  have scale (x : ℝ) : x * s / 90 = x / distanceAnnulusRadius p := by
    rw [he]
    ring
  have radius (z : Fin n) :
      rad p o s z / 90 = dist (p z) (configCentroid p) / distanceAnnulusRadius p :=
    scale _
  refine ⟨fun z => cellOf (rad p o s z), price w p o s, ?_,
    price_sum hw.1 hp hgp o s hs, ?_⟩
  · intro z
    rw [← radius z]
    have h := (cellOf_mem (a := rad p o s z) (ann z)).1
    linarith only [h]
  · intro z r hr
    rw [← radius z, ← scale r]
    exact local_price hw hp hgp o s hs ann (priceW_symm hw.1 p o s) z r hr

end Esgk.ShellBalance
