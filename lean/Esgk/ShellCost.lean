/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellTables
import Esgk.ShellSmall

/-! Integer cost checks for the weighted charge of a shell. -/

namespace Esgk.ShellBalance

/-- Check each ordered choice of leaf bins and each choice of relative sides. -/
def costOK (j i : Nat) (u : Row) : Bool :=
  perLeaf j i fun k =>
    Nat.ble (u.arm k) (u.budget 1) &&
    perLeaf j i fun l =>
      let arms := Nat.add (u.arm k) (u.arm l)
      let pair x := Nat.ble arms (Nat.add (u.budget 2) (u.base k l x))
      pair false && pair true &&
      perLeaf j i fun m =>
        let arms := Nat.add arms (u.arm m)
        let triple x y := Nat.ble arms
          (Nat.add (Nat.add (Nat.add (u.budget 3) (u.base k l x))
            (u.base k m y)) (u.base l m (x == y)))
        triple false false && triple false true && triple true false && triple true true

private theorem side_eq (p q r : Bool) :
    ((p == q) == (p == r)) = (q == r) := by
  cases p <;> cases q <;> cases r <;> rfl

/-- The integer budget and the arm and base bounds imply the shell charge bound. -/
theorem costOK_sound {n : ℕ} (W F H L : Fin n → Fin n → ℝ) (Y : ℝ)
    (z : Fin n) (s : Finset (Fin n)) (C : ℝ → ℝ)
    (hW : ∀ a b, W a b = W b a) (hs : s.card ≤ 3)
    (j i : Nat) (u : Row) (k : Fin n → Nat) (b : Fin n → Bool)
    (ok : costOK j i u = true)
    (hp : ∀ a ∈ s, k a < 11 ∧ possible j i (k a) = true)
    (hc : ∀ d : Nat, d < 4 →
      C d + Y * d * (3 - (d : ℝ)) + (u.budget d : ℝ) / 100000000 ≤ 1 + d)
    (ha : ∀ a ∈ s, W z a + F z a + H z a - L z a + 1 ≤ (u.arm (k a) : ℝ) / 100000000)
    (hb : ∀ a ∈ s, ∀ a' ∈ s, a ≠ a' →
      (u.base (k a) (k a') (b a == b a') : ℝ) / 100000000 ≤ W a a') :
    C s.card + charge W F H L Y z s ≤ 1 := by
  unfold costOK at ok
  have checkOne (a : Fin n) (hma : a ∈ s) :=
    Bool.and_eq_true_iff.mp (of_perLeaf ok (hp a hma).1 (hp a hma).2)
  have checkTwo (a a' : Fin n) (hma : a ∈ s) (hma' : a' ∈ s) :=
    Bool.and_eq_true_iff.mp (of_perLeaf (checkOne a hma).2 (hp a' hma').1 (hp a' hma').2)
  apply small_charge_le W F H L Y z s C hW hs
  · have hbudget := hc 0 (by decide)
    have hnonneg : (0 : ℝ) ≤ (u.budget 0 : ℝ) / 100000000 := by positivity
    norm_num at hbudget
    linarith only [hbudget, hnonneg]
  · intro a hma
    have hbudget := hc 1 (by decide)
    norm_num at hbudget
    have hcost : (u.arm (k a) : ℝ) ≤ u.budget 1 := by
      exact_mod_cast Nat.le_of_ble_eq_true (checkOne a hma).1
    linarith only [hbudget, ha a hma, hcost]
  · intro a hma a' hma' hne
    have hbudget := hc 2 (by decide)
    norm_num at hbudget
    have checks := Bool.and_eq_true_iff.mp (checkTwo a a' hma hma').1
    have hcostNat : u.arm (k a) + u.arm (k a') ≤
        u.budget 2 + u.base (k a) (k a') (b a == b a') := by
      cases b a == b a'
      · exact Nat.le_of_ble_eq_true checks.1
      · exact Nat.le_of_ble_eq_true checks.2
    have hcost := Nat.cast_le (α := ℝ).mpr hcostNat
    push_cast at hcost
    linarith only [hbudget, ha a hma, ha a' hma', hb a hma a' hma' hne, hcost]
  · intro a hma a' hma' a'' hma'' haa' haa'' ha'a''
    have hbudget := hc 3 (by decide)
    norm_num at hbudget
    have checks := of_perLeaf (checkTwo a a' hma hma').2
      (hp a'' hma'').1 (hp a'' hma'').2
    simp only [Bool.and_eq_true] at checks
    have hcostNat : u.arm (k a) + u.arm (k a') + u.arm (k a'') ≤ u.budget 3 +
        u.base (k a) (k a') (b a == b a') + u.base (k a) (k a'') (b a == b a'') +
        u.base (k a') (k a'') (b a' == b a'') := by
      rw [← side_eq (b a) (b a') (b a'')]
      cases b a == b a' <;> cases b a == b a''
      · exact Nat.le_of_ble_eq_true checks.1.1.1
      · exact Nat.le_of_ble_eq_true checks.1.1.2
      · exact Nat.le_of_ble_eq_true checks.1.2
      · exact Nat.le_of_ble_eq_true checks.2
    have hcost := Nat.cast_le (α := ℝ).mpr hcostNat
    push_cast at hcost
    linarith only [hbudget, ha a hma, ha a' hma', ha a'' hma'',
      hb a hma a' hma' haa', hb a hma a'' hma'' haa'', hb a' hma' a'' hma'' ha'a'', hcost]

end Esgk.ShellBalance
