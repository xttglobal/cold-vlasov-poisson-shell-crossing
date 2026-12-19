/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Segment
import ColdSheet.Three.Early.Derivative

/-! # C¹ Lipschitz estimate at the same regularisation scale -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ColdSheet.Three.Early
open Geometry

theorem source_change {Γ χ : Potential} {K : Field} {k M : ℝ}
    (hg : IsGreen Γ K) (hχ : Mollifier χ) (hk : k ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ X Y : Field, ContDiff ℝ 1 X → ContDiff ℝ 1 Y →
      (∀ q, ‖fderiv ℝ X q‖ ≤ M) → (∀ q p, 2*k*td q p ≤ td (X q) (X p)) →
      ∀ D ∈ Icc (0:ℝ) k, (∀ q, ‖fderiv ℝ Y q - fderiv ℝ X q‖ ≤ D) →
      (∀ q p, ‖(Y q-Y p) - (X q-X p)‖ ≤ D*td q p) →
      ∀ q, let H := softened K χ ε
           ‖F H Y q - F H X q‖ ≤ L*(1-Real.log ε)*D ∧
           ‖fderiv ℝ (F H Y) q - fderiv ℝ (F H X) q‖ ≤ L*(1-Real.log ε)*D := by
  have hs := softBounds hg hχ
  obtain ⟨C,hC,hb⟩ := scale_bounds hg.2.1 hs
  let A := C/k^3 + C/k^4*M
  have hk' := hk.1
  have hA : 0 < A := by unfold A; positivity
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨A*(64*(2+(Real.log 2)⁻¹)),by positivity,?_⟩
  intro ε he X Y hx hy hDX hlow D hd hd' hinc q H
  have hD := hd.1
  obtain ⟨hK',_,hbound⟩ := hb ε he
  have hK : Differentiable ℝ H := (hs.1 ε he.1).differentiable (by simp)
  have hseg (p) := segment hk ⟨td_nonneg q p,td_le_one q p⟩ he.1
    (x := X q-X p) (y := Y q-Y p) (by rw [Limit.td_sub]; exact hlow _ _) hd.1 hd.2
    (hinc _ _) hK hK' hbound hC
  have hu : A*D * (64*(2+(Real.log 2)⁻¹)*(1-Real.log ε)) =
      A*(64*(2+(Real.log 2)⁻¹))*(1-Real.log ε)*D := by ring
  constructor
  · have hix : Integrable (fun p => H (X q-X p)) dq :=
      integrable_dq_cont (hK.continuous.comp (continuous_const.sub hx.continuous))
    have hiy : Integrable (fun p => H (Y q-Y p)) dq :=
      integrable_dq_cont (hK.continuous.comp (continuous_const.sub hy.continuous))
    refine le_trans ?_ hu.le
    refine integral_change (q := q) he (by positivity) hiy hix ?_
    intro p
    have ha : C/k^3 ≤ A := le_add_of_nonneg_right (by positivity)
    exact (hseg p).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha hD) (by have := he.1; have := td_nonneg q p; positivity))
  · rw [force_derivative hK hK' hbound he.1 hy, force_derivative hK hK' hbound he.1 hx]
    refine le_trans ?_ hu.le
    refine integral_change (q := q) he (by positivity) (derivPair_integrable hK' hy.continuous q)
      (derivPair_integrable hK' hx.continuous q) ?_
    intro p
    refine (compose_change (hseg p).2.1 (hseg p).2.2 (hDX q) (hd' q)).trans_eq ?_
    unfold A row
    ring

end ColdSheet.Three.Early
