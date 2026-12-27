/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Esgk.ShellBasic

/-! Bounds on the two shell offsets over a rectangular box.
See docs/skeptic-erdos98-shell-bound-2026-12-13.md. -/
noncomputable section
namespace Esgk.ShellBalance

/-- A quadratic with leading coefficient −1 attains its minimum at an endpoint.
The difference formula avoids any division by the width of the interval. -/
private theorem quadratic_nonneg {l t u c : ℝ} (f : ℝ → ℝ)
    (hf : ∀ x y, f x - f y = (x - y) * (c - x - y))
    (hlt : l ≤ t) (htu : t ≤ u) (hl : 0 ≤ f l) (hu : 0 ≤ f u) : 0 ≤ f t := by
  rcases le_total (2 * t) c with h | h
  · refine hl.trans (sub_nonneg.mp ?_)
    rw [hf]
    exact mul_nonneg (sub_nonneg.mpr hlt) (by linarith)
  · refine hu.trans (sub_nonneg.mp ?_)
    rw [hf]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htu) (by linarith)

/-- Numerator of the squared line offset minus the requested squared lower bound,
as a function of the three squared input lengths. -/
private def score (x y z L : ℝ) : ℝ := 2*(x+y)*z - z^2 - (x-y)^2 - 4*z*L^2

theorem le_line_of_box {al a ah bl b bh rl r rh L : ℝ}
    (hal : 0 ≤ al) (ha₁ : al ≤ a) (ha₂ : a ≤ ah)
    (hbl : 0 ≤ bl) (hb₁ : bl ≤ b) (hb₂ : b ≤ bh)
    (hrl : 0 < rl) (hr₁ : rl ≤ r) (hr₂ : r ≤ rh)
    (hc : ∀ x, x = al ∨ x = ah → ∀ y, y = bl ∨ y = bh → ∀ z, z = rl ∨ z = rh →
      4*z^2*L^2 ≤ 2*(x^2+y^2)*z^2-z^4-(x^2-y^2)^2) :
    L ≤ line a b r := by
  have hr : 0 < r := hrl.trans_le hr₁
  have h : 0 ≤ score (a^2) (b^2) (r^2) L := by
    suffices hx : ∀ x, x = al ∨ x = ah → 0 ≤ score (x^2) (b^2) (r^2) L by
      exact quadratic_nonneg (c := 2 * (r^2 + b^2)) (fun x => score x (b^2) (r^2) L)
        (by intros; unfold score; ring)
        (pow_le_pow_left₀ hal ha₁ 2) (pow_le_pow_left₀ (hal.trans ha₁) ha₂ 2)
        (hx al (.inl rfl)) (hx ah (.inr rfl))
    intro x hx
    suffices hy : ∀ y, y = bl ∨ y = bh → 0 ≤ score (x^2) (y^2) (r^2) L by
      exact quadratic_nonneg (c := 2 * (r^2 + x^2)) (fun y => score (x^2) y (r^2) L)
        (by intros; unfold score; ring)
        (pow_le_pow_left₀ hbl hb₁ 2) (pow_le_pow_left₀ (hbl.trans hb₁) hb₂ 2)
        (hy bl (.inl rfl)) (hy bh (.inr rfl))
    intro y hy
    suffices hz : ∀ z, z = rl ∨ z = rh → 0 ≤ score (x^2) (y^2) (z^2) L by
      exact quadratic_nonneg (c := 2 * (x^2 + y^2) - 4 * L^2)
        (fun z => score (x^2) (y^2) z L) (by intros; unfold score; ring)
        (pow_le_pow_left₀ hrl.le hr₁ 2) (pow_le_pow_left₀ hr.le hr₂ 2)
        (hz rl (.inl rfl)) (hz rh (.inr rfl))
    intro z hz
    unfold score
    rw [← pow_mul, sub_nonneg]
    exact hc x hx y hy z hz
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 4 * r^2)]
  unfold score at h
  linarith only [h]

theorem bis_le_of_box {al a ah bl b bh rl r H : ℝ}
    (hal : 0 ≤ al) (ha₁ : al ≤ a) (ha₂ : a ≤ ah)
    (hbl : 0 ≤ bl) (hb₁ : bl ≤ b) (hb₂ : b ≤ bh)
    (hrl : 0 < rl) (hr₁ : rl ≤ r) (hH : 0 ≤ H)
    (h₁ : ah^2 - bl^2 ≤ 2 * rl * H) (h₂ : bh^2 - al^2 ≤ 2 * rl * H) :
    bis a b r ≤ H := by
  have hr : 0 < r := hrl.trans_le hr₁
  apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
  rw [mul_comm H]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr₁ (by norm_num : (0 : ℝ) ≤ 2)) hH)
  rw [abs_le]
  constructor
  · linarith only [h₂, pow_le_pow_left₀ hal ha₁ 2, pow_le_pow_left₀ (hbl.trans hb₁) hb₂ 2]
  · exact (sub_le_sub (pow_le_pow_left₀ (hal.trans ha₁) ha₂ 2)
      (pow_le_pow_left₀ hbl hb₁ 2)).trans h₁

theorem bis_nonneg {a b r : ℝ} (hr : 0 < r) : 0 ≤ bis a b r :=
  div_nonneg (abs_nonneg _) (by positivity)

theorem line_nonneg (a b r : ℝ) : 0 ≤ line a b r := Real.sqrt_nonneg _

theorem bis_le_ninety {a b r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 90)
    (hb : 0 ≤ b) (hb' : b ≤ 90) (hr : 0 < r) (hab : a ≤ b + r) (hba : b ≤ a + r) :
    bis a b r ≤ 90 := by
  unfold bis
  rw [div_le_iff₀ (by positivity : 0 < 2*r), sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  calc
    _ ≤ 180 * r := mul_le_mul (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem line_le_ninety {a b r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 90)
    (hb : 0 ≤ b) (hb' : b ≤ 90) : line a b r ≤ 90 := by
  apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 90)).mpr
  have hd : 0 ≤ (a^2-b^2)^2 / (4*r^2) := by positivity
  linarith only [hd, sq_nonneg r, pow_le_pow_left₀ ha ha' 2, pow_le_pow_left₀ hb hb' 2]

end Esgk.ShellBalance
