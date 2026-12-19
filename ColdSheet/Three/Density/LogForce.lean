/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Bootstrap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Integrating the terminal force bound of Section 11

Differentiate A(s) + (t-s) DV(s). The factor (t-s) absorbs the singular
denominator before integration. Use the explicit primitive of a logarithm
as a comparison function, with no improper integral at the endpoint. -/
noncomputable section
open Set Real
namespace ColdSheet.Three.Density

private def barrier (a T L C s : ℝ) : ℝ :=
  C * ((T-a)*(L+2) - (T-s)*(L+1+log (T-a)-log (T-s)))

private lemma barrier_deriv (a T L C s : ℝ) (hs : s < T) :
    HasDerivAt (barrier a T L C) (C * (L + log (T-a) - log (T-s))) s := by
  have ht : 0 < T-s := sub_pos.mpr hs
  have h : HasDerivAt (fun x : ℝ => T-x) (-1) s := (hasDerivAt_id' s).const_sub T
  have hh := ((h.mul ((h.log ht.ne').const_sub (L+1+log (T-a)))).const_sub
    ((T-a)*(L+2))).const_mul C
  apply hh.congr_deriv
  field_simp
  ring

theorem log_force_displacement {a t T L C : ℝ} (hat : a ≤ t) (ht : t < T)
    (hl : 0 ≤ L) (hc : 0 ≤ C) {f v w : ℝ → E}
    (hf : ∀ s ∈ Icc a t, HasDerivAt f (v s) s)
    (hv : ∀ s ∈ Icc a t, HasDerivAt v (w s) s) (h₀ : ‖v a‖ ≤ C)
    (hw : ∀ s ∈ Icc a t, (T-s) * ‖w s‖ ≤ C * (L + log (T-a) - log (T-s))) :
    ‖f t - f a‖ ≤ C * ((T-a)*(L+2)) := by
  let g := fun s => f s + (t-s) • v s - f a
  have hd (s : ℝ) (hs : s ∈ Icc a t) : HasDerivAt g ((t-s) • w s) s := by
    have hu : HasDerivAt (fun x : ℝ => t-x) (-1) s := (hasDerivAt_id' s).const_sub t
    have he := ((hf s hs).add (hu.smul (hv s hs))).sub_const (f a)
    exact he.congr_deriv (by simp)
  have hb (s : ℝ) (hs : s ∈ Icc a t) := barrier_deriv a T L C s (hs.2.trans_lt ht)
  have hinit : ‖g a‖ ≤ barrier a T L C a := by
    rw [show g a = (t-a) • v a from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hat)]
    refine (mul_le_mul (sub_le_sub_right ht.le a) h₀ (norm_nonneg _)
      (sub_nonneg.mpr (hat.trans ht.le))).trans_eq ?_
    unfold barrier
    ring
  have hle (s : ℝ) (hs : s ∈ Ico a t) :
      ‖(t-s) • w s‖ ≤ C * (L + log (T-a) - log (T-s)) := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.le s) (norm_nonneg _)).trans
      (hw s (Ico_subset_Icc_self hs))
  have hh := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := g) (f' := fun s => (t-s) • w s)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hinit (fun s hs => (hb s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hb s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hle
    (right_mem_Icc.mpr hat)
  have hlog := Real.log_le_log (sub_pos.mpr ht) (sub_le_sub_left hat T)
  rw [show g t = f t - f a by simp [g]] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (sub_pos.mpr ht).le (by linarith))) hc)

theorem deformation_log_bound {K : Field} {φ : Potential} {Y : Sheet} {T a t C L : ℝ}
    (hY : Classical K φ Y (Ico 0 T)) (ha : 0 < a) (ht : t ∈ Ico a T)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (q : E) (h₀ : ‖DV Y a q‖ ≤ C)
    (hforce : ∀ s ∈ Icc a t, (T-s) * ‖fderiv ℝ (F K (Y.x s)) q‖ ≤
      C * (L + log (T-a) - log (T-s))) :
    ‖A Y t q - A Y a q‖ ≤ C * ((T-a)*(L+2)) := by
  have hat := ht.1.trans_lt ht.2
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hc (mul_nonneg (sub_pos.mpr hat).le (by linarith)))
  intro z
  have hs (s : ℝ) (h : s ∈ Icc a t) : s ∈ Ioo 0 T := ⟨ha.trans_le h.1,h.2.trans_lt ht.2⟩
  have h₁ (s : ℝ) (h : s ∈ Icc a t) :
      HasDerivAt (fun r => A Y r q z) (DV Y s q z) s := by
    have h' := hs s h
    exact label_time_derivative hY.1.2.2.1 h'
      (fun p => ((hY.1.2.1 s (Ioo_subset_Ico_self h')).2.2 p).hasDerivAt
        (Ico_mem_nhds h'.1 h'.2)) q z
  have h₂ (s : ℝ) (h : s ∈ Icc a t) :
      HasDerivAt (fun r => DV Y r q z) (fderiv ℝ (F K (Y.x s)) q z) s := by
    have h' := hs s h
    exact label_time_derivative hY.1.2.2.2.1 h'
      (fun p => ((hY.1.2.2.2.2 s (Ioo_subset_Ico_self h') p).2).hasDerivAt
        (Ico_mem_nhds h'.1 h'.2)) q z
  rw [sub_apply]
  refine (log_force_displacement ht.1 ht.2 hl (mul_nonneg hc (norm_nonneg z)) h₁ h₂
    ((DV Y a q).le_of_opNorm_le h₀ z) ?_).trans_eq (by ring)
  intro s h
  have hb := (fderiv ℝ (F K (Y.x s)) q).le_opNorm z
  refine (mul_le_mul_of_nonneg_left hb (sub_pos.mpr (hs s h).2).le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hforce s h) (norm_nonneg z)).trans_eq (by ring)

end ColdSheet.Three.Density
