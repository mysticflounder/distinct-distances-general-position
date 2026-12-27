/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellCosine
import Esgk.ShellGrid

/-! Natural-number certificate for the inward cosine of an arm. -/
namespace Esgk.ShellBalance

private def upperCorner (u t b n d : ℕ) : Bool :=
  decide ((u+t)^2*d ≤ b^2*d + 2*u*t*n)

private def lowerCorner (u t b n d : ℕ) : Bool :=
  decide (b^2*d + 2*u*t*n ≤ (u+t)^2*d)

private def lowerEdge (u t0 t1 b n d : ℕ) : Bool :=
  lowerCorner u t0 b n d && lowerCorner u t1 b n d &&
    (decide (u*n < (u+t0)*d) || decide ((u+t1)*d < u*n) ||
      decide ((u*n)^2 + (b*d)^2 ≤ 2*(u*n)*(u*d)))

/-- The encoded value of a cosine x is (1+x)·10¹⁵. The two extreme bounds
follow from the geometric range, including in a bin touching zero length. -/
def cosOK (j i k lo hi : ℕ) : Bool :=
  let d := 10^15
  let a := lowerEdgeRadius j
  let a' := upperEdgeRadius j
  let b := lowerEdgeRadius k
  let b' := upperEdgeRadius k
  decide (hi ≤ 2*d) &&
    (decide (lo = 0) || (decide (0 < i) &&
      lowerEdge a i (i+1) b' lo d && lowerEdge i a a' b' lo d)) &&
    (decide (hi = 2*d) || (decide (0 < i) &&
      upperCorner a i b hi d && upperCorner a (i+1) b hi d &&
      upperCorner a' i b hi d && upperCorner a' (i+1) b hi d))

private theorem upperCorner_sound {u t b n d : ℕ}
    (hd : 0 < (d : ℝ)) (ok : upperCorner u t b n d = true) :
    cosCorner u t b (((n : ℝ)-d)/d) := by
  simp only [upperCorner, decide_eq_true_eq] at ok
  have h : ((u : ℝ)+t)^2*d ≤ (b : ℝ)^2*d + 2*(u : ℝ)*t*n := by exact_mod_cast ok
  unfold cosCorner
  field_simp
  linarith only [h]

private theorem lowerCorner_sound {u t b n d : ℕ}
    (hd : 0 < (d : ℝ)) (ok : lowerCorner u t b n d = true) :
    2*(u : ℝ)*t*(((n : ℝ)-d)/d) ≤ (u : ℝ)^2 + (t : ℝ)^2 - (b : ℝ)^2 := by
  simp only [lowerCorner, decide_eq_true_eq] at ok
  have h : (b : ℝ)^2*d + 2*(u : ℝ)*t*n ≤ ((u : ℝ)+t)^2*d := by exact_mod_cast ok
  field_simp
  linarith only [h]

private theorem lowerEdge_sound {u t0 t1 b n d : ℕ}
    (hd : 0 < (d : ℝ)) (ok : lowerEdge u t0 t1 b n d = true) :
    cosEdge u t0 t1 b (((n : ℝ)-d)/d) := by
  simp only [lowerEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  refine ⟨lowerCorner_sound hd ok.1.1, lowerCorner_sound hd ok.1.2, ?_⟩
  intro hl hr
  rcases ok.2 with (h | h) | h
  · have hc : (u : ℝ)*n < ((u : ℝ)+t0)*d := by exact_mod_cast h
    field_simp at hl
    linarith only [hl, hc]
  · have hc : ((u : ℝ)+t1)*d < (u : ℝ)*n := by exact_mod_cast h
    field_simp at hr
    linarith only [hr, hc]
  · have hc : ((u : ℝ)*n)^2 + ((b : ℝ)*d)^2 ≤ 2*((u : ℝ)*n)*((u : ℝ)*d) := by
      exact_mod_cast h
    field_simp
    linarith only [hc]

theorem cosOK_sound {j i k lo hi : ℕ} {a r b : ℝ} (ok : cosOK j i k lo hi = true)
    (ha : a ∈ Set.Icc (lowerEdgeRadius j : ℝ) (upperEdgeRadius j : ℝ))
    (hr : r ∈ Set.Icc (i:ℝ) (i+1))
    (hb : b ∈ Set.Icc (lowerEdgeRadius k : ℝ) (upperEdgeRadius k : ℝ))
    (hx : cosine a r b ∈ Set.Icc (-1:ℝ) 1) :
    -1 ≤ ((lo:ℝ)-10^15)/10^15 ∧ ((hi:ℝ)-10^15)/10^15 ≤ 1 ∧
      cosine a r b ∈ Set.Icc (((lo:ℝ)-10^15)/10^15) (((hi:ℝ)-10^15)/10^15) := by
  simp only [cosOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hhi, hlow⟩, hhigh⟩ := ok
  have hd : 0 < ((10^15 : ℕ) : ℝ) := by norm_num
  have ha0 : (0:ℝ) < lowerEdgeRadius j := by exact_mod_cast lowerEdgeRadius_pos j
  have hb0 : (0:ℝ) ≤ lowerEdgeRadius k := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [Nat.cast_nonneg (α := ℝ) lo]
  · have h : (hi : ℝ) ≤ 2*10^15 := by exact_mod_cast hhi
    linarith only [h]
  · rcases hlow with h | ⟨⟨hi0, e0⟩, e1⟩
    · subst lo
      norm_num
      exact hx.1
    · have he0 := lowerEdge_sound hd e0
      have he1 := lowerEdge_sound hd e1
      norm_num at he0 he1 ⊢
      exact le_cosine_of_edges ha0 ha.1 ha.2 (by exact_mod_cast hi0 : 0 < (i:ℝ))
        hr.1 hr.2 (hb0.trans hb.1) hb.2 he0 he1
  · rcases hhigh with h | ⟨⟨⟨⟨hi0, c00⟩, c01⟩, c10⟩, c11⟩
    · subst hi
      norm_num
      exact hx.2
    · have h00 := upperCorner_sound hd c00
      have h01 := upperCorner_sound hd c01
      have h10 := upperCorner_sound hd c10
      have h11 := upperCorner_sound hd c11
      norm_num at h00 h01 h10 h11 ⊢
      exact cosine_le_of_corners ha0 ha.1 ha.2 (by exact_mod_cast hi0 : 0 < (i:ℝ))
        hr.1 hr.2 hb0 hb.1 h00 h01 h10 h11

end Esgk.ShellBalance
