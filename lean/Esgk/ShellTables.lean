/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellGrid

/-! Integer witnesses for the weighted shell inequalities, in units of 10⁻⁸.
Both the directed adjustment and the arm sum carry a bias of 10⁸. -/
namespace Esgk.ShellBalance

structure Weights where
  w : Nat → Nat → Nat → Nat
  f : Nat → Nat → Nat → Nat
  y : Nat → Nat

structure Row where
  lo : Nat → Nat
  hi : Nat → Nat
  up : Nat → Nat
  dn : Nat → Nat
  arm : Nat → Nat
  idx : Nat → Nat → Bool → Nat
  base : Nat → Nat → Bool → Nat
  budget : Nat → Nat

def possible (j i k : Nat) : Bool :=
  Nat.ble (lowerEdgeRadius j) (upperEdgeRadius k + (i+1)) &&
  Nat.ble (lowerEdgeRadius k) (upperEdgeRadius j + (i+1)) &&
  Nat.ble i (upperEdgeRadius j + upperEdgeRadius k)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

theorem of_every {f : Nat → Bool} {n : Nat} (h : every f n = true)
    {k : Nat} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : k = n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

def perLeaf (j i : Nat) (f : Nat → Bool) : Bool :=
  every (fun k => !(possible j i k) || f k) 11

theorem of_perLeaf {j i : Nat} {f : Nat → Bool} (h : perLeaf j i f = true)
    {k : Nat} (hk : k < 11) (hp : possible j i k = true) : f k = true := by
  simpa [hp] using of_every h hk

end Esgk.ShellBalance
