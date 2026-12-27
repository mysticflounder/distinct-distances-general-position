/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBalance
import Esgk.ThinAnnulus

/-! Basic quantities in the weighted shell argument.
See docs/skeptic-erdos98-shell-bound-2026-12-13.md, F1–F5. -/
noncomputable section
namespace Esgk.ShellBalance

def bis (a b r : ℝ) : ℝ := |a^2-b^2| / (2*r)
def line (a b r : ℝ) : ℝ :=
  Real.sqrt ((a^2+b^2)/2-r^2/4-(a^2-b^2)^2/(4*r^2))
def cosine (a r b : ℝ) : ℝ := (a^2+r^2-b^2)/(2*a*r)
def separation (x y : ℝ) (same : Bool) : ℝ :=
  x*y + if same then Real.sqrt ((1-x^2)*(1-y^2)) else -Real.sqrt ((1-x^2)*(1-y^2))

def charge {n : ℕ} (W F H L : Fin n → Fin n → ℝ) (Y : ℝ) (z : Fin n)
    (s : Finset (Fin n)) : ℝ :=
  (∑ a ∈ s, (W z a + F z a + H z a - L z a)) -
    (∑ e ∈ s.offDiag, W e.1 e.2) / 2 + Y * s.card * (3 - (s.card : ℝ))

def moment (j : Fin 11) (a r d : ℝ) : ℝ :=
  37962963 / 100000000 * d + (-6413896 / 100000000) * (2*d - (6-d)*r^2) +
    (rowH j * ((3-d)*r^2-d*(1-a^2)) + rowV j * ((5 / 36)*d-(3-d)))

end Esgk.ShellBalance
