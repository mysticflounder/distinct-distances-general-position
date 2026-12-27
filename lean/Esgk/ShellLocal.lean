/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellPrices
import Esgk.ShellCheck

/-! # Local price bound on an actual distance shell

Choose the checked row from the center radius and shell length. Every neighbor
has a permitted radial cell. The signs of its transverse coordinates determine
which of the two checked bounds to use for each base.
-/

namespace Esgk.ShellBalance

open EuclideanGeometry

private theorem arm_bound {W F H L U D A : ℕ} (hu : H ≤ U) (hd : D ≤ L)
    (h : W + F + U ≤ A + D) :
    (W : ℝ) / 100000000 + ((F : ℝ) / 100000000 - 1) + (H : ℝ) / 100000000 -
      (L : ℝ) / 100000000 + 1 ≤ (A : ℝ) / 100000000 := by
  have h' : (W : ℝ) + F + H ≤ A + L := by
    exact_mod_cast (show W + F + H ≤ A + L by omega)
  linarith only [h']

theorem local_price {n : ℕ} {p : Config n} {w : Weights} (hw : Valid w)
    (hp : Function.Injective p) (hgp : InGeneralPosition (Config.toFinset p))
    (o : Point) (s : ℝ) (hs : 0 < s)
    (ann : ∀ z, dist (p z) o * s ∈ Set.Icc (innerEdgeRadius : ℝ) 90)
    (sym : ∀ a b, priceW w p o s a b = priceW w p o s b a)
    (z : Fin n) (r : ℝ) (hr : r ∈ OrderedDistanceValues p) :
    moment (cellOf (rad p o s z)) (rad p o s z / 90) (r*s/90)
      ((DistanceOutNeighborsAtValue p z r).card : ℝ) + price w p o s z r ≤ 1 := by
  obtain ⟨hr0, hr180, hcard, heq⟩ := shell_facts hp hgp o s hs ann z r hr
  let k := binOf p o s
  let i := lb (r*s)
  let S := DistanceOutNeighborsAtValue p z r
  let b := fun a => side o (p z) (p a)
  have hk (a) : k a < 11 := (cellOf (rad p o s a)).isLt
  have hrad (a) : rad p o s a ∈ Set.Icc (lowerEdgeRadius (k a) : ℝ) (upperEdgeRadius (k a) : ℝ) :=
    cellOf_mem (ann a)
  have hInner : (0 : ℝ) < innerEdgeRadius := by exact_mod_cast innerEdgeRadius_pos
  have hpos (a) : 0 < rad p o s a := hInner.trans_le (ann a).1
  have hlen : r*s ∈ Set.Icc (i : ℝ) (i + 1) := lb_mem ⟨hr0.le, hr180⟩
  obtain ⟨u, hu⟩ := hw.2 (k z) (hk z) i (lb_lt _)
  simp only [rowOK, Bool.and_eq_true] at hu
  obtain ⟨⟨⟨hm, hl⟩, hb⟩, hc⟩ := hu
  have tri (a) (ha : a ∈ S) :
      rad p o s z ≤ rad p o s a + r*s ∧ rad p o s a ≤ rad p o s z + r*s ∧
      r*s ≤ rad p o s z + rad p o s a := by
    have ht := scaled_triangle o (p z) (p a) hs
    rw [heq a ha] at ht
    exact ht
  have hpossible (a) (ha : a ∈ S) : k a < 11 ∧ possible (k z) i (k a) = true := by
    obtain ⟨h1, h2, h3⟩ := tri a ha
    obtain ⟨ht, ht', ht''⟩ := dist_triangle_mem (hrad z) (hrad a) hlen h1 h2 h3
    simp only [possible, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hk a, ⟨ht, ht'⟩, ht''⟩
  have leaf (a) (ha : a ∈ S) := Bool.and_eq_true_iff.mp
    (of_perLeaf hl (hk a) (hpossible a ha).2)
  have hcos (a) (ha : a ∈ S) := cosOK_sound
    (Bool.and_eq_true_iff.mp (leaf a ha).1).1 (hrad z) hlen (hrad a)
    (cosine_mem (hpos z) hr0 (hpos a).le (by rw [add_comm]; exact (tri a ha).1)
      (tri a ha).2.2 (tri a ha).2.1)
  refine costOK_sound (priceW w p o s) (priceF w p o s) (priceH w p o s) (priceL w p o s)
    (priceY w) z S (moment (cellOf (rad p o s z)) (rad p o s z / 90) (r*s/90))
    sym hcard (k z) i u k b hc hpossible ?_ ?_ ?_
  · intro d hd
    exact momentOK_sound (j := cellOf (rad p o s z)) (of_every hm hd) (hrad z) hlen
  · intro a ha
    obtain ⟨hup, hdn, hbis, hline⟩ := offsetOK_sound
      (Bool.and_eq_true_iff.mp (leaf a ha).1).2 (hrad z) hlen (hrad a) hr0
      (ann z).2 (ann a).2 (tri a ha).1 (tri a ha).2.1
    have hza : len p s z a = r*s := heq a ha
    unfold priceW priceF priceH priceL
    rw [hza]
    exact arm_bound (y_upper hw.1 hup hbis) (y_lower hw.1 hdn hline)
      (Nat.ble_eq.mp (leaf a ha).2)
  · intro a ha a' ha' _
    have hboth := Bool.and_eq_true_iff.mp
      (of_perLeaf (of_perLeaf hb (hk a) (hpossible a ha).2) (hk a') (hpossible a' ha').2)
    have hbase : baseOK w i u (k a) (k a') (b a == b a') = true := by
      cases (b a == b a')
      · exact hboth.1
      · exact hboth.2
    simp only [baseOK, Bool.and_eq_true, Nat.ble_eq] at hbase
    have ht : len p s a a' ≤ (upperEdgeRadius (k a) : ℝ) + (upperEdgeRadius (k a') : ℝ) :=
      (scaled_triangle o (p a) (p a') hs).2.2.trans (add_le_add (hrad a).2 (hrad a').2)
    have hidx := chordOK_sound hbase.1 (hcos a ha) (hcos a' ha') hlen ht
      (arm_chord o (p z) (p a) (p a') s (r*s) hs (hpos z) hr0 (heq a ha) (heq a' ha'))
    have hweight := hbase.2.trans (weight_lower hw.1 (hk a) (hk a') hidx)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hweight) (by norm_num)

end Esgk.ShellBalance
