/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic

/-! Real polynomial tests for the arm cosine on a box of radii and lengths. -/
noncomputable section
namespace Esgk.ShellBalance

/-- Upper bound test at a corner, with the positive denominator cleared. -/
def cosCorner (a r b U : ℝ) : Prop :=
  a^2 + r^2 - b^2 ≤ 2*a*r*U

/-- Lower bound test along an edge. The last check is at the vertex of the
quadratic obtained by clearing the cosine denominator. -/
def cosEdge (u t0 t1 b L : ℝ) : Prop :=
  2*u*t0*L ≤ u^2 + t0^2 - b^2 ∧
  2*u*t1*L ≤ u^2 + t1^2 - b^2 ∧
  (t0 ≤ u*L → u*L ≤ t1 → (u*L)^2 ≤ u^2 - b^2)

private theorem cosCorner.swap {a r b U : ℝ} (h : cosCorner a r b U) :
    cosCorner r a b U := by
  unfold cosCorner at *
  linarith only [h]

private theorem cosCorner.between {u t0 t t1 b U : ℝ}
    (h0 : cosCorner u t0 b U) (h1 : cosCorner u t1 b U)
    (ht : t0 ≤ t) (ht' : t ≤ t1) : cosCorner u t b U := by
  unfold cosCorner at *
  rcases le_total t (u*U) with h | h
  · have hh : 0 ≤ (t-t0)*(2*u*U-t-t0) :=
      mul_nonneg (sub_nonneg.mpr ht) (by linarith only [h, ht])
    linarith only [h0, hh]
  · have hh : 0 ≤ (t1-t)*(t1+t-2*u*U) :=
      mul_nonneg (sub_nonneg.mpr ht') (by linarith only [h, ht'])
    linarith only [h1, hh]

/-- Four corner tests at the minimum leaf radius suffice for an upper bound. -/
theorem cosine_le_of_corners {a0 a a1 r0 r r1 b0 b U : ℝ}
    (ha0 : 0 < a0) (ha : a0 ≤ a) (ha' : a ≤ a1)
    (hr0 : 0 < r0) (hr : r0 ≤ r) (hr' : r ≤ r1)
    (hb0 : 0 ≤ b0) (hb : b0 ≤ b)
    (h00 : cosCorner a0 r0 b0 U) (h01 : cosCorner a0 r1 b0 U)
    (h10 : cosCorner a1 r0 b0 U) (h11 : cosCorner a1 r1 b0 U) :
    cosine a r b ≤ U := by
  have h : cosCorner a r b0 U :=
    ((h00.between h01 hr hr').swap.between (h10.between h11 hr hr').swap ha ha').swap
  have hd : 0 < 2*a*r := mul_pos (mul_pos (by norm_num) (ha0.trans_le ha)) (hr0.trans_le hr)
  unfold cosine
  apply (div_le_iff₀ hd).mpr
  unfold cosCorner at h
  linarith only [h, pow_le_pow_left₀ hb0 hb 2]

private theorem cosEdge.between {u t0 t t1 b L : ℝ}
    (h : cosEdge u t0 t1 b L) (ht : t0 ≤ t) (ht' : t ≤ t1) :
    2*u*t*L ≤ u^2 + t^2 - b^2 := by
  rcases h with ⟨h0, h1, hv⟩
  rcases le_total t0 (u*L) with hl | hl
  · rcases le_total (u*L) t1 with hr | hr
    · linarith only [hv hl hr, sq_nonneg (t-u*L)]
    · have hh : 0 ≤ (t1-t)*(2*u*L-t-t1) :=
        mul_nonneg (sub_nonneg.mpr ht') (by linarith only [hr, ht'])
      linarith only [h1, hh]
  · have hh : 0 ≤ (t-t0)*(t+t0-2*u*L) :=
      mul_nonneg (sub_nonneg.mpr ht) (by linarith only [hl, ht])
    linarith only [h0, hh]

/-- Scale both arguments by the same factor until the first hits its lower
endpoint. The cross product hypothesis keeps the second argument on the edge. -/
private theorem cosEdge.scale {u0 u t0 t t1 b L : ℝ}
    (h : cosEdge u0 t0 t1 b L) (hu0 : 0 < u0) (hu : u0 ≤ u)
    (ht0 : 0 < t) (ht : t ≤ t1) (hc : t0*u ≤ u0*t) :
    2*u*t*L ≤ u^2 + t^2 - b^2 := by
  have hup := hu0.trans_le hu
  let s := u0/u
  have hs : 0 < s := div_pos hu0 hup
  have hs' : s ≤ 1 := (div_le_one hup).mpr hu
  have hsu : s*u = u0 := div_mul_cancel₀ _ hup.ne'
  have hlow : t0 ≤ s*t := by
    apply (mul_le_mul_iff_left₀ hup).mp
    calc
      t0*u ≤ u0*t := hc
      _ = (s*t)*u := by rw [← hsu]; ring
  have hhigh : s*t ≤ t1 := (mul_le_of_le_one_left ht0.le hs').trans ht
  have he := h.between hlow hhigh
  rw [← hsu] at he
  have hb : s^2*b^2 ≤ b^2 :=
    mul_le_of_le_one_left (sq_nonneg b) (pow_le_one₀ hs.le hs')
  apply (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp
  linarith only [he, hb]

/-- The two edges at the lower endpoints suffice for a lower bound at the
maximum leaf radius. -/
theorem le_cosine_of_edges {a0 a a1 r0 r r1 b b1 L : ℝ}
    (ha0 : 0 < a0) (ha : a0 ≤ a) (ha' : a ≤ a1)
    (hr0 : 0 < r0) (hr : r0 ≤ r) (hr' : r ≤ r1)
    (hb0 : 0 ≤ b) (hb : b ≤ b1)
    (haedge : cosEdge a0 r0 r1 b1 L) (hredge : cosEdge r0 a0 a1 b1 L) :
    L ≤ cosine a r b := by
  have hap := ha0.trans_le ha
  have hrp := hr0.trans_le hr
  have hd : 0 < 2*a*r := mul_pos (mul_pos (by norm_num) hap) hrp
  unfold cosine
  apply (le_div_iff₀ hd).mpr
  have hbb := pow_le_pow_left₀ hb0 hb 2
  rcases le_total (r0*a) (a0*r) with hc | hc
  · linarith only [haedge.scale ha0 ha hrp hr' hc, hbb]
  · linarith only [hredge.scale hr0 hr hap ha' hc, hbb]

end Esgk.ShellBalance
