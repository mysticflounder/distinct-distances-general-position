/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellCosCheck
import Esgk.ShellChordCheck
import Esgk.ShellOffsetCheck
import Esgk.ShellMomentCheck
import Esgk.ShellCost
import Esgk.ShellWeights

/-! A certificate row encloses all arms and chords in one center and length
box, then bounds the cost of every choice of up to three signed leaves. -/
namespace Esgk.ShellBalance

def leafOK (w : Weights) (j i : Nat) (u : Row) (k : Nat) : Bool :=
  cosOK j i k (u.lo k) (u.hi k) &&
  offsetOK j i k (u.up k) (u.dn k) &&
  Nat.ble (w.w j k i + w.f j k i + w.y (u.up k)) (u.arm k + w.y (u.dn k))

def baseOK (w : Weights) (i : Nat) (u : Row) (k l : Nat) (same : Bool) : Bool :=
  chordOK i k l (u.lo k) (u.hi k) (u.lo l) (u.hi l) (u.idx k l same) same &&
  Nat.ble (u.base k l same) (w.w k l (u.idx k l same))

def rowOK (w : Weights) (j i : Nat) (u : Row) : Bool :=
  every (fun d => momentOK j i d (w.y 100) (u.budget d)) 4 &&
  perLeaf j i (leafOK w j i u) &&
  (perLeaf j i fun k => perLeaf j i fun l =>
    baseOK w i u k l false && baseOK w i u k l true) &&
  costOK j i u

def Valid (w : Weights) : Prop :=
  weightsOK w = true ∧ ∀ j < 11, ∀ i < 180, ∃ u, rowOK w j i u = true

end Esgk.ShellBalance
