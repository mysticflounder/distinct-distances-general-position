/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellChord
import Esgk.ShellGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Integer comparison for a shell base length

The encoded cosines are shifted by one before scaling. Expanding the
difference of squares in the signed radical comparison cancels a common
factor of the scale squared. Both comparisons then use natural numbers.
-/

namespace Esgk.ShellBalance

def chordCornerOK (i idx a b : ℕ) (same : Bool) : Bool :=
  let u := 10^15
  let q := 2*(i+1)^2
  let w := (idx+1)^2
  let pos := decide (q*u*(a+b) < q*a*b + w*u^2)
  let left := q^2*(a^2+b^2) + 2*q*w*a*b + w^2*u^2
  let right := 2*q^2*a*b + 2*q*w*u*(a+b)
  if same then pos || decide (left < right) else pos && decide (right < left)

/-- Certify that the base lies below the next bin cut, or is in range
of the final cumulative bound. -/
def chordOK (i k l a b c d idx : ℕ) (same : Bool) : Bool :=
  decide (idx = 179) || (decide (idx < 179) &&
    (decide (upperEdgeRadius k + upperEdgeRadius l < idx+1) || decide (2*(i+1) < idx+1) ||
      ((same || decide (2*10^15 < a+c) || decide (b+d < 2*10^15)) &&
        chordCornerOK i idx a c same && chordCornerOK i idx a d same &&
        chordCornerOK i idx b c same && chordCornerOK i idx b d same)))

private theorem chordCorner_real {q u w a b : ℝ} {same : Bool}
    (hq : 0 < q) (hu : 0 < u)
    (hx : (a-u)/u ∈ Set.Icc (-1 : ℝ) 1) (hy : (b-u)/u ∈ Set.Icc (-1 : ℝ) 1)
    (h : let pos := q*u*(a+b) < q*a*b + w*u^2
         let left := q^2*(a^2+b^2) + 2*q*w*a*b + w^2*u^2
         let right := 2*q^2*a*b + 2*q*w*u*(a+b)
         if same then pos ∨ left < right else pos ∧ right < left) :
    (q-w)/q < separation ((a-u)/u) ((b-u)/u) same := by
  let x := (a-u)/u
  let y := (b-u)/u
  let z := q*a*b + w*u^2 - q*u*(a+b)
  let s := Real.sqrt ((1-x^2)*(1-y^2))
  let v := q*u^2*s
  have hs : s^2 = (1-x^2)*(1-y^2) := by
    apply Real.sq_sqrt
    change x ∈ Set.Icc (-1 : ℝ) 1 at hx
    change y ∈ Set.Icc (-1 : ℝ) 1 at hy
    exact mul_nonneg (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])
  have hv : 0 ≤ v := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hz : z = (q*(x*y) - (q-w))*u^2 := by
    unfold z x y
    field_simp
    ring
  have he : z^2 - v^2 =
      (q^2*(a^2+b^2) + 2*q*w*a*b + w^2*u^2 -
      (2*q^2*a*b + 2*q*w*u*(a+b))) * u^2 := by
    unfold v z
    rw [mul_pow (q*u^2), hs]
    unfold x y
    field_simp
    ring
  have hsign : 0 < z + (if same then v else -v) := by
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · have hpos : 0 < z := sub_pos.mpr h.1
      have hsq : 0 < z^2 - v^2 := he ▸ by exact mul_pos (sub_pos.mpr h.2) (sq_pos_of_pos hu)
      nlinarith
    · rcases h with hpos | hneg
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hpos) hv
      · have hsq : z^2 - v^2 < 0 := by
          rw [he]
          exact mul_neg_of_neg_of_pos (sub_neg.mpr hneg) (sq_pos_of_pos hu)
        nlinarith
  rw [div_lt_iff₀ hq]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg u)
  rw [hz] at hsign
  change (q-w)*u^2 < (x*y + (if same then s else -s))*q*u^2
  unfold v at hsign
  cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsign ⊢ <;>
    linarith only [hsign]

private theorem chordCornerOK_sound {i idx a b : ℕ} {same : Bool}
    (ok : chordCornerOK i idx a b same = true)
    (hx : ((a:ℝ)-10^15)/10^15 ∈ Set.Icc (-1 : ℝ) 1)
    (hy : ((b:ℝ)-10^15)/10^15 ∈ Set.Icc (-1 : ℝ) 1) :
    (2*((i:ℝ)+1)^2 - ((idx:ℝ)+1)^2)/(2*((i:ℝ)+1)^2) <
      separation (((a:ℝ)-10^15)/10^15) (((b:ℝ)-10^15)/10^15) same := by
  refine chordCorner_real (by positivity) (by positivity) hx hy ?_
  cases same <;> simp only [chordCornerOK, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok ⊢ <;> exact_mod_cast ok

private theorem chord_lt_cut {t r s R D : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (hD : 0 < D) (he : t^2 = 2*r^2*(1-s)) (hs : (2*R^2-D^2)/(2*R^2) < s) :
    t < D := by
  have ht : t^2 < D^2 := by
    rw [he]
    by_cases h : 0 ≤ 1-s
    · have hsq : 2*r^2 ≤ 2*R^2 := by nlinarith
      refine (mul_le_mul_of_nonneg_right hsq h).trans_lt ?_
      linarith only [(div_lt_iff₀ (by positivity : 0 < 2*R^2)).mp hs]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)).trans_lt
        (sq_pos_of_pos hD)
  nlinarith

/-- Soundness of the cumulative bin test. The last bin has no further cut. -/
theorem chordOK_sound {i k l a b c d idx : ℕ} {same : Bool} {x y r t : ℝ}
    (ok : chordOK i k l a b c d idx same = true)
    (hx : -1 ≤ ((a:ℝ)-10^15)/10^15 ∧ ((b:ℝ)-10^15)/10^15 ≤ 1 ∧
      x ∈ Set.Icc (((a:ℝ)-10^15)/10^15) (((b:ℝ)-10^15)/10^15))
    (hy : -1 ≤ ((c:ℝ)-10^15)/10^15 ∧ ((d:ℝ)-10^15)/10^15 ≤ 1 ∧
      y ∈ Set.Icc (((c:ℝ)-10^15)/10^15) (((d:ℝ)-10^15)/10^15))
    (hr : r ∈ Set.Icc (i:ℝ) (i+1))
    (ht : t ≤ (upperEdgeRadius k : ℝ) + (upperEdgeRadius l : ℝ))
    (he : t^2 = 2*r^2*(1 - separation x y same)) :
    idx ≤ 179 ∧ (idx = 179 ∨ t < (idx:ℝ)+1) := by
  simp only [chordOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with hend | ⟨hi, h⟩
  · exact ⟨hend.le, Or.inl hend⟩
  refine ⟨hi.le, Or.inr ?_⟩
  rcases h with (hlim | hdiam) | hcorners
  · exact ht.trans_lt (by exact_mod_cast hlim)
  all_goals
    refine chord_lt_cut ((Nat.cast_nonneg i).trans hr.1) hr.2 (by positivity)
      (by positivity) he ?_
  · have hdiam' : 2*((i:ℝ)+1) < (idx:ℝ)+1 := by exact_mod_cast hdiam
    refine lt_of_lt_of_le ?_ (separation_ge_neg_one same
      ⟨hx.1.trans hx.2.2.1, hx.2.2.2.trans hx.2.1⟩
      ⟨hy.1.trans hy.2.2.1, hy.2.2.2.trans hy.2.1⟩)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hdiam', (Nat.cast_nonneg (α := ℝ) i)]
  · rcases hcorners with ⟨⟨⟨⟨hopp, hac⟩, had⟩, hbc⟩, hbd⟩
    have hab := hx.2.2.1.trans hx.2.2.2
    have hcd := hy.2.2.1.trans hy.2.2.2
    have ha := And.intro hx.1 (hab.trans hx.2.1)
    have hb := And.intro (hx.1.trans hab) hx.2.1
    have hc := And.intro hy.1 (hcd.trans hy.2.1)
    have hd := And.intro (hy.1.trans hcd) hy.2.1
    refine lt_separation hx.1 hx.2.1 hy.1 hy.2.1 hx.2.2 hy.2.2
      (chordCornerOK_sound hac ha hc) (chordCornerOK_sound had ha hd)
      (chordCornerOK_sound hbc hb hc) (chordCornerOK_sound hbd hb hd) ?_
    intro hs hlo hhi
    rcases hopp with (heq | hl) | hh
    · simp [hs] at heq
    · have hl' : 2*(10:ℝ)^15 < (a:ℝ)+c := by exact_mod_cast hl
      linarith only [hlo, hl']
    · have hh' : (b:ℝ)+d < 2*(10:ℝ)^15 := by exact_mod_cast hh
      linarith only [hhi, hh']

end Esgk.ShellBalance
