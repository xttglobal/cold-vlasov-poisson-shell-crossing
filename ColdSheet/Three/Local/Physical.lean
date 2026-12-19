/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Basic
import ColdSheet.Three.Density.ForceBound
import ColdSheet.Three.Density.ConvolutionLog
import ColdSheet.Three.Before.Tidal
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Smooth fields before crossing. The mean acceleration vanishes by
exchange of the two labels, with absolute integrability verified. -/
noncomputable section
open MeasureTheory Set Filter ColdSheet.Three.Density
open scoped ContDiff
namespace ColdSheet.Three.Local

variable {Γ r : Potential} {K Y : Field}

theorem conv_smooth (hg : IsGreen Γ K) (hp : Periodic3 r) (hs : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (convolution K r) := by
  refine contDiff_infty.mpr ?_
  intro n
  induction n generalizing r with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun x => (convolution_hasFDeriv hg hp hs x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (convolution_hasFDeriv hg hp hs x).differentiableAt,by simp,fun v => ?_⟩
    simp_rw [convolution_direction hg hp hs]
    exact ih (fun x y h => congrArg (fun L : E →L[ℝ] ℝ => L v) (hp.derivative x y h))
      ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma force_smooth (hg : IsGreen Γ K) (hl : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < jac Y q) : ContDiff ℝ ∞ (F K Y) := by
  have hb := hl.bijective hc hp
  rw [force_convolution hg hl hc hp hb]
  exact (conv_smooth hg (hl.rho_periodic hb) (rho_smooth hc hp hb)).comp hc

lemma force_integral (hg : IsGreen Γ K) (hl : Lift Y) (hc : ContDiff ℝ ∞ Y)
    {j : ℝ} (hj : 0 < j) (hp : ∀ q, j ≤ jac Y q) :
    (∀ q, Absolute K Y q) ∧ (∫ q, F K Y q ∂dq) = 0 := by
  have hb := hl.bijective hc (fun q => hj.trans_le (hp q))
  obtain ⟨_,hb₁⟩ := force_bounded hg.2.1 hg.2.2.2.1 hj hl hc hb.1 hp
  let e := axes 0
  let W := fun z => ‖K z‖ • e
  have hw : Periodic3 W := by
    intro x y h
    simp only [W,hg.2.1 x y h]
  obtain ⟨B,hB⟩ := force_bounded hw (hg.2.2.2.1.norm.smul_const e) hj hl hc hb.1 hp
  let f := fun p : E × E => K (Y p.1 - Y p.2)
  have hm : Measurable f :=
    hg.measurable.comp ((hc.continuous.comp continuous_fst).sub
      (hc.continuous.comp continuous_snd)).measurable
  have hi : Integrable f (dq.prod dq) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun q => (hb₁ q).1),?_⟩
    apply Integrable.of_bound (hm.norm.stronglyMeasurable.integral_prod_right' (ν := dq)).aestronglyMeasurable B
    refine Eventually.of_forall fun q => ?_
    have h := (hB q).2
    unfold F W at h
    rw [integral_smul_const,norm_smul,show ‖e‖ = 1 from axes.norm_eq_one _,mul_one] at h
    exact h
  have hswap := integral_integral_swap (f := fun q p => K (Y q - Y p)) hi
  have he : (∫ q, F K Y q ∂dq) = -(∫ q, F K Y q ∂dq) := by
    unfold F
    refine hswap.trans ?_
    simp only [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p =>
      integral_congr_ae (Eventually.of_forall fun q => ?_))
    change K (Y q-Y p) = -K (Y p-Y q)
    rw [← neg_sub (Y p) (Y q),hg.2.2.2.2.2.2.2.1]
  exact ⟨fun q => (hb₁ q).1,Kernel.self_neg he⟩

end ColdSheet.Three.Local
