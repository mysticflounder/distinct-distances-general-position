/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellTables
import Esgk.ShellBasic

/-!
# Global checks on the shell weights

The integer arrays have 180 length bins and 101 offset values. Checking adjacent
entries suffices to transfer the bounds to any pair of ordered bin indices.
-/

namespace Esgk.ShellBalance

/-- Check the directed flow in its biased representation and compare adjacent entries
only within each array's range. -/
def weightsOK (w : Weights) : Bool :=
  every (fun i => Nat.ble (w.y i) (w.y (i + 1))) 100 &&
    every (fun j => every (fun k =>
      every (fun i => Nat.beq (w.w j k i) (w.w k j i) &&
        Nat.beq (w.f j k i + w.f k j i) 200000000) 180 &&
      every (fun i => Nat.ble (w.w j k (i + 1)) (w.w j k i)) 179) 11) 11

noncomputable def yb (x : ℝ) : Nat := min 100 ⌊10 * x / 9⌋₊
noncomputable def lb (x : ℝ) : Nat := min 179 ⌊x⌋₊

theorem yb_le (t : ℝ) : yb t ≤ 100 := min_le_left _ _

theorem lb_lt (t : ℝ) : lb t < 180 :=
  Nat.lt_succ_of_le (min_le_left _ _)

/-- The last length bin includes its right endpoint. -/
theorem lb_mem {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 180) :
    t ∈ Set.Icc (lb t : ℝ) (lb t + 1) := by
  refine ⟨le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le h.1), ?_⟩
  unfold lb
  rcases le_total 179 ⌊t⌋₊ with hlast | hsmall
  · rw [min_eq_left hlast]
    norm_num
    exact h.2
  · rw [min_eq_right hsmall]
    exact (Nat.lt_floor_add_one t).le

private theorem floor_bound {x : ℝ} {i : Nat} (h : x < (i : ℝ) + 1) : ⌊x⌋₊ ≤ i := by
  apply Nat.le_of_lt_succ
  exact (Nat.floor_lt' (Nat.succ_ne_zero i)).mpr (by simpa using h)

variable {w : Weights}

private theorem symmetric_entries (ok : weightsOK w = true) {j k i : Nat}
    (hj : j < 11) (hk : k < 11) (hi : i < 180) :
    w.w j k i = w.w k j i ∧ w.f j k i + w.f k j i = 200000000 := by
  rw [weightsOK, Bool.and_eq_true] at ok
  have h := of_every (of_every ok.2 hj) hk
  rw [Bool.and_eq_true] at h
  have hs := of_every h.1 hi
  simpa only [Bool.and_eq_true, Nat.beq_eq] using hs

theorem weight_symm (ok : weightsOK w = true) {j k i : Nat}
    (hj : j < 11) (hk : k < 11) (hi : i < 180) : w.w j k i = w.w k j i :=
  (symmetric_entries ok hj hk hi).1

theorem flow_symm (ok : weightsOK w = true) {j k i : Nat}
    (hj : j < 11) (hk : k < 11) (hi : i < 180) : w.f j k i + w.f k j i = 200000000 :=
  (symmetric_entries ok hj hk hi).2

theorem weight_lower (ok : weightsOK w = true) {j k idx : Nat} {t : ℝ}
    (hj : j < 11) (hk : k < 11) (hidx : idx ≤ 179 ∧ (idx = 179 ∨ t < (idx : ℝ) + 1)) :
    w.w j k idx ≤ w.w j k (lb t) := by
  rw [weightsOK, Bool.and_eq_true] at ok
  have h := of_every (of_every ok.2 hj) hk
  rw [Bool.and_eq_true] at h
  have anti : AntitoneOn (w.w j k) (Set.Iic 179) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Iic
    intro i _ _ hi
    exact Nat.le_of_ble_eq_true (of_every h.2 (show i < 179 from hi))
  apply anti (Nat.le_of_lt_succ (lb_lt t)) hidx.1
  rcases hidx.2 with hlast | hlt
  · exact (min_le_left _ _).trans hlast.ge
  · exact (min_le_right _ _).trans (floor_bound hlt)

private theorem y_mono (ok : weightsOK w = true) : MonotoneOn w.y (Set.Iic 100) := by
  apply monotoneOn_of_le_succ Set.ordConnected_Iic
  intro i _ _ hi
  rw [weightsOK, Bool.and_eq_true] at ok
  exact Nat.le_of_ble_eq_true (of_every ok.1 (show i < 100 from hi))

theorem y_upper (ok : weightsOK w = true) {hi : Nat} {t : ℝ}
    (hhi : hi ≤ 100) (ht : 10 * t < 9 * ((hi : ℝ) + 1)) : w.y (yb t) ≤ w.y hi := by
  apply y_mono ok (yb_le t) hhi
  exact (min_le_right _ _).trans (floor_bound (by linarith))

theorem y_lower (ok : weightsOK w = true) {lo : Nat} {t : ℝ}
    (hlo : lo ≤ 100) (ht : 9 * (lo : ℝ) ≤ 10 * t) : w.y lo ≤ w.y (yb t) := by
  apply y_mono ok hlo (yb_le t)
  exact le_min hlo (Nat.le_floor (by linarith))

theorem y_cap (ok : weightsOK w = true) (t : ℝ) : w.y (yb t) ≤ w.y 100 :=
  y_mono ok (yb_le t) (le_refl 100) (yb_le t)

end Esgk.ShellBalance
