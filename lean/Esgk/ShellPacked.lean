/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellCheck

/-! Packing is outside the soundness argument. Each decoded witness must
pass all the checks in ShellCheck regardless of how it was constructed. -/
namespace Esgk.ShellBalance

inductive Bank where
  | single (n : Nat)
  | split (left right : Bank)

def Bank.get : Bank → Nat → Nat
  | .single n, _ => n
  | .split l r, i => bif Nat.beq (i%2) 0 then l.get (i/2) else r.get (i/2)

def fieldAt (width data i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight data (Nat.mul i width)) (Nat.pow 2 width)

def unpackWeights (w f : Bank) (y : Nat) : Weights where
  w j k := fieldAt 32 (w.get (j*11+k))
  f j k := fieldAt 32 (f.get (j*11+k))
  y := fieldAt 32 y

def unpackRow (lo hi up dn arm idx base budget : Nat) : Row where
  lo := fieldAt 52 lo
  hi := fieldAt 52 hi
  up := fieldAt 8 up
  dn := fieldAt 8 dn
  arm := fieldAt 32 arm
  idx k l same := fieldAt 8 idx (2*(11*k+l) + (bif same then 1 else 0))
  base k l same := fieldAt 32 base (2*(11*k+l) + (bif same then 1 else 0))
  budget := fieldAt 32 budget

def Covers (w : Weights) (j a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → ∃ u, rowOK w j i u = true

theorem Covers.one {w : Weights} {j i : Nat} {u : Row}
    (h : rowOK w j i u = true) : Covers w j i (i+1) := by
  intro t hl hr
  have : t = i := by omega
  exact ⟨u, this.symm ▸ h⟩

theorem Covers.join {w : Weights} {j a b c : Nat}
    (l : Covers w j a b) (r : Covers w j b c) : Covers w j a c := by
  intro i ha hc
  by_cases h : i < b
  · exact l i ha h
  · exact r i (by omega) hc

end Esgk.ShellBalance
