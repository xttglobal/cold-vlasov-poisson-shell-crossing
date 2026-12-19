/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Moment
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A square-root clock for the displacement

The derivative of x(s) + (t-s)v(s) includes the factor t-s. The remaining
inverse square root has a continuous primitive up to the target time. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density

private lemma root_clock {a t L D : ℝ} {f g : ℝ → ℝ} (ht : a ≤ t)
    (hd : ∀ s ∈ Icc a t, HasDerivAt f (g s) s)
    (ha : ‖f a‖ ≤ D)
    (hb : ∀ s ∈ Ico a t, ‖g s‖ ≤ L / √(t-s)) :
    f t ≤ D + 2*L*√(t-a) := by
  let B := fun s => D + 2*L*(√(t-a) - √(t-s))
  have hB : Continuous B := continuous_const.add (continuous_const.mul
    (continuous_const.sub (continuous_const.sub continuous_id').sqrt))
  have hB' (s : ℝ) (hs : s ∈ Ico a t) :
      HasDerivWithinAt B (L / √(t-s)) (Ici s) s := by
    have hu := ((hasDerivAt_id' s).const_sub t).sqrt (sub_pos.mpr hs.2).ne'
    refine (((hu.const_sub (√(t-a))).const_mul (2*L)).const_add D).hasDerivWithinAt.congr_deriv ?_
    ring
  have hm := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := f) (f' := g) (B := B) (B' := fun s => L / √(t-s))
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simpa only [B,sub_self,mul_zero,add_zero] using ha)
    hB.continuousOn hB' hb (right_mem_Icc.mpr ht)
  simpa only [B,sub_self,sqrt_zero,sub_zero] using (le_abs_self (f t)).trans hm

theorem root_displacement_bound {K : Field} {φ : Potential} {Y : Sheet} {T a t L : ℝ}
    (h : SmoothSheet K φ Y (Ico 0 T)) (ha : 0 < a) (ht : t ∈ Ico a T)
    (hF : ∀ s ∈ Ico a t, (∃ M : ℝ, ∀ p, ‖F K (Y.x s) p‖ ≤ M) ∧
      Summable (fun j => modulus (F K (Y.x s)) (scale j)) ∧
      (t-s)*seminorm (F K (Y.x s)) ≤ L / √(t-s)) :
    seminorm (Y.x t - Y.x a) ≤ (t-a) * seminorm (Y.v a) + 2*L*√(t-a) := by
  have ha' : a ∈ Ico 0 T := ⟨ha.le,ht.1.trans_lt ht.2⟩
  have ht' : t ∈ Ico 0 T := ⟨ha.le.trans ht.1,ht.2⟩
  have hp := displacement_periodic (h.2.1 t ht').1 (h.2.1 a ha').1
  have hc := (slice_smooth h.2.2.1 ht').continuous.sub (slice_smooth h.2.2.1 ha').continuous
  choose q v hv he using fun j => modulus_attained hp hc (scale_pos j)
  choose l hl hl' using fun j => exists_dual_vector'' ℝ (secondDiff (Y.x t - Y.x a) (q j) (v j))
  refine Real.tsum_le_of_sum_range_le (fun j => modulus_nonneg _ (scale_pos j).le) ?_
  intro n
  let f : ℝ → Field := fun s p => Y.x s p + (t-s) • Y.v s p - Y.x a p
  let g : ℝ → Field := fun s => (t-s) • F K (Y.x s)
  have hd (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivAt (fun u => moment q v l n (f u)) (moment q v l n (g s)) s := by
    refine moment_deriv _ _ _ _ fun p => ?_
    have hs' : s ∈ Ico 0 T := ⟨ha.le.trans hs.1,hs.2.trans_lt ht.2⟩
    have hn := Ico_mem_nhds (ha.trans_le hs.1) hs'.2
    have hx := ((h.2.1 s hs').2.2 p).hasDerivAt hn
    have hv' := ((h.2.2.2.2 s hs' p).2).hasDerivAt hn
    have hu : HasDerivAt (fun x : ℝ => t-x) (-1) s := (hasDerivAt_id' s).const_sub t
    exact ((hx.add (hu.smul hv')).sub_const (Y.x a p)).congr_deriv (by simp [g])
  have hb (s : ℝ) (hs : s ∈ Ico a t) : ‖moment q v l n (g s)‖ ≤ L / √(t-s) := by
    obtain ⟨⟨M,hM⟩,hsum,hL⟩ := hF s hs
    exact (moment_norm (q := q) n hv hl hM hsum (sub_nonneg.mpr hs.2.le)).trans hL
  have he₁ : f t = Y.x t - Y.x a := by funext p; simp [f]
  have he₂ : f a = (t-a) • Y.v a := by funext p; simp [f]
  have he₃ : (∑ j ∈ Finset.range n, modulus (Y.x t - Y.x a) (scale j)) =
      moment q v l n (f t) := by
    rw [he₁, moment]
    exact Finset.sum_congr rfl fun j _ => by rw [he, hl', RCLike.ofReal_real_eq_id]; rfl
  have hvp := (h.2.1 a ha').2.1
  have hvc := slice_smooth h.2.2.2.1 ha'
  obtain ⟨M,hM⟩ := hvp.bounded hvc.continuous
  have hi := moment_norm (q := q) n hv hl hM (summable_smooth hvc hvp.derivative)
    (sub_nonneg.mpr ht.1)
  rw [he₃]
  exact root_clock ht.1 hd (by rw [he₂]; exact hi) hb

end ColdSheet.Three.Density
