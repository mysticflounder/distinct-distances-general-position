/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic
import Esgk.ShellGrid

/-! Charge formulas for shells of cardinality at most three and the interval
form of the triangle inequalities. -/

namespace Esgk.ShellBalance

open Finset

/-- The bounds for the four possible shell sizes give a bound for the charge. -/
theorem small_charge_le {n : ℕ} (W F H L : Fin n → Fin n → ℝ) (Y : ℝ)
    (z : Fin n) (s : Finset (Fin n)) (C : ℝ → ℝ)
    (hW : ∀ a b, W a b = W b a) (hs : s.card ≤ 3)
    (h0 : C 0 ≤ 1)
    (h1 : ∀ a ∈ s, C 1 + (W z a + F z a + H z a - L z a) + Y * 2 ≤ 1)
    (h2 : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      C 2 + (W z a + F z a + H z a - L z a) + (W z b + F z b + H z b - L z b) -
        W a b + Y * 2 ≤ 1)
    (h3 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
      C 3 + (W z a + F z a + H z a - L z a) + (W z b + F z b + H z b - L z b) +
        (W z c + F z c + H z c - L z c) - W a b - W a c - W b c ≤ 1) :
    C s.card + charge W F H L Y z s ≤ 1 := by
  have hcard : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcard with hcard | hcard | hcard | hcard
  · rw [card_eq_zero.mp hcard]
    simpa [charge] using h0
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    have hbound := h1 a (by simp)
    simp [charge]
    linarith only [hbound]
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    have hoff : ({a, b} : Finset (Fin n)).offDiag = {(a, b), (b, a)} := by
      ext e
      rcases e with ⟨u, v⟩
      simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, huv⟩ <;>
          first | exact False.elim (huv rfl) | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm]
    have hbound := h2 a (by simp) b (by simp) hab
    rw [charge, hcard, hoff]
    simp [sum_insert, hab, hab.symm, hW b a]
    linarith only [hbound]
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
    have hoff : ({a, b, c} : Finset (Fin n)).offDiag =
        {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)} := by
      ext e
      rcases e with ⟨u, v⟩
      simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl, huv⟩ <;>
          first | exact False.elim (huv rfl) | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
    have hbound := h3 a (by simp) b (by simp) c (by simp) hab hac hbc
    rw [charge, hcard, hoff]
    simp [sum_insert, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
      hW b a, hW c a, hW c b]
    linarith only [hbound]

/-- Triangle inequalities on the lengths imply inequalities on the interval indices. -/
theorem dist_triangle_mem {a b r : ℝ} {j k i : ℕ}
    (ha : a ∈ Set.Icc (lowerEdgeRadius j : ℝ) (upperEdgeRadius j : ℝ))
    (hb : b ∈ Set.Icc (lowerEdgeRadius k : ℝ) (upperEdgeRadius k : ℝ))
    (hr : r ∈ Set.Icc (i : ℝ) (i + 1))
    (h1 : a ≤ b + r) (h2 : b ≤ a + r) (h3 : r ≤ a + b) :
    lowerEdgeRadius j ≤ upperEdgeRadius k + (i + 1) ∧
    lowerEdgeRadius k ≤ upperEdgeRadius j + (i + 1) ∧ i ≤ upperEdgeRadius j + upperEdgeRadius k := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast ha.1.trans (h1.trans (add_le_add hb.2 hr.2))
  · exact_mod_cast hb.1.trans (h2.trans (add_le_add ha.2 hr.2))
  · exact_mod_cast hr.1.trans (h3.trans (add_le_add ha.2 hb.2))

end Esgk.ShellBalance
