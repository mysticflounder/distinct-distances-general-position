/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellWeights
import Esgk.ShellCells

/-! Real prices assigned to a scaled configuration by the integer tables. -/
noncomputable section
namespace Esgk.ShellBalance
variable {n : ℕ}

def rad (p : Config n) (o : Point) (s : ℝ) (a : Fin n) := dist (p a) o * s
def len (p : Config n) (s : ℝ) (a b : Fin n) := dist (p a) (p b) * s
def binOf (p : Config n) (o : Point) (s : ℝ) (a : Fin n) := (cellOf (rad p o s a)).val
def priceW (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.w (binOf p o s a) (binOf p o s b) (lb (len p s a b)) : ℝ) / 100000000
def priceF (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.f (binOf p o s a) (binOf p o s b) (lb (len p s a b)) : ℝ) / 100000000 - 1
def priceH (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.y (yb (bis (rad p o s a) (rad p o s b) (len p s a b))) : ℝ) / 100000000
def priceL (w : Weights) (p : Config n) (o : Point) (s : ℝ) (a b : Fin n) : ℝ :=
  (w.y (yb (line (rad p o s a) (rad p o s b) (len p s a b))) : ℝ) / 100000000
def priceY (w : Weights) : ℝ := (w.y 100 : ℝ) / 100000000
def price (w : Weights) (p : Config n) (o : Point) (s : ℝ) (z : Fin n) (r : ℝ) :=
  charge (priceW w p o s) (priceF w p o s) (priceH w p o s) (priceL w p o s)
    (priceY w) z (DistanceOutNeighborsAtValue p z r)

end Esgk.ShellBalance
