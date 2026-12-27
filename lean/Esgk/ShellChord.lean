/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Cosine bounds for shell bases

For leaves on the same side, enclosing an ordered pair of cosines in a
larger interval increases the angle difference. For opposite sides,
reflect the second interval and negate the resulting separation cosine.
-/

namespace Esgk.ShellBalance

private theorem separation_same {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    separation x y true = Real.cos (Real.arccos x - Real.arccos y) := by
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  simp only [separation, if_true, Real.sqrt_mul h, Real.cos_sub,
    Real.cos_arccos hx.1 hx.2, Real.cos_arccos hy.1 hy.2, Real.sin_arccos]

private theorem separation_reflect (x y : ℝ) :
    separation x y false = -separation x (-y) true := by
  simp [separation, add_comm]

private theorem separation_swap (x y : ℝ) :
    separation x y true = separation y x true := by
  simp only [separation, mul_comm x y, mul_comm (1 - x ^ 2) (1 - y ^ 2)]

theorem separation_ge_neg_one {x y : ℝ} (same : Bool)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    -1 ≤ separation x y same := by
  cases same
  · have hny : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩
    rw [separation_reflect, separation_same hx hny]
    exact neg_le_neg (Real.cos_le_one _)
  · rw [separation_same hx hy]
    exact Real.neg_one_le_cos _

private theorem separation_nested {a x y d : ℝ} (ha : -1 ≤ a) (hd : d ≤ 1)
    (hax : a ≤ x) (hxy : x ≤ y) (hyd : y ≤ d) :
    separation a d true ≤ separation x y true := by
  have had := hax.trans (hxy.trans hyd)
  rw [separation_same ⟨ha, had.trans hd⟩ ⟨ha.trans had, hd⟩,
    separation_same ⟨ha.trans hax, hxy.trans (hyd.trans hd)⟩
      ⟨ha.trans (hax.trans hxy), hyd.trans hd⟩]
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (Real.arccos_le_arccos hxy))
    ((sub_le_self _ (Real.arccos_nonneg d)).trans (Real.arccos_le_pi a))
    (sub_le_sub (Real.arccos_le_arccos hax) (Real.arccos_le_arccos hyd))

private theorem separation_of_corners {a b c d x y : ℝ} {same : Bool}
    {P : ℝ → Prop} (up : ∀ {u v : ℝ}, P u → u ≤ v → P v)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hac : P (separation a c same)) (had : P (separation a d same))
    (hbc : P (separation b c same)) (hbd : P (separation b d same))
    (hopp : same = false → a + c ≤ 0 → 0 ≤ b + d → P (-1)) :
    P (separation x y same) := by
  cases same
  · by_cases hl : a + c ≤ 0
    · by_cases hr : 0 ≤ b + d
      · exact up (hopp rfl hl hr) (separation_ge_neg_one false
          ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨hc.trans hy.1, hy.2.trans hd⟩)
      · rw [separation_reflect] at hbd ⊢
        exact up hbd (neg_le_neg (separation_nested (ha.trans hx.1)
          (neg_le.mp (hc.trans hy.1)) hx.2 (by linarith) (neg_le_neg hy.2)))
    · rw [separation_reflect, separation_swap] at hac ⊢
      exact up hac (neg_le_neg (separation_nested (neg_le_neg (hy.2.trans hd))
        (hx.2.trans hb) (neg_le_neg hy.1) (by linarith) hx.1))
  · rcases le_total x y with h | h
    · exact up had (separation_nested ha hd hx.1 h hy.2)
    · rw [separation_swap] at hbc ⊢
      exact up hbc (separation_nested hc hb hy.1 h hx.2)

/-- The four corners give a lower bound, with an extra check for antipodal
leaves when the first cosine interval meets the reflected second interval. -/
theorem separation_lower {a b c d x y t : ℝ} {same : Bool}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hac : t ≤ separation a c same) (had : t ≤ separation a d same)
    (hbc : t ≤ separation b c same) (hbd : t ≤ separation b d same)
    (hopp : same = false → a + c ≤ 0 → 0 ≤ b + d → t ≤ -1) :
    t ≤ separation x y same :=
  separation_of_corners (P := (t ≤ ·)) (fun h h' ↦ h.trans h')
    ha hb hc hd hx hy hac had hbc hbd hopp

/-- Strict corner bounds give a strict bound throughout the box. -/
theorem lt_separation {a b c d x y t : ℝ} {same : Bool}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d)
    (hac : t < separation a c same) (had : t < separation a d same)
    (hbc : t < separation b c same) (hbd : t < separation b d same)
    (hopp : same = false → a + c ≤ 0 → 0 ≤ b + d → t < -1) :
    t < separation x y same :=
  separation_of_corners (P := (t < ·)) (fun h h' ↦ h.trans_le h')
    ha hb hc hd hx hy hac had hbc hbd hopp

end Esgk.ShellBalance
