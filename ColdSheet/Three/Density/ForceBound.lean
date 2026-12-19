/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.LocalIntegral
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Absolute convergence and bounded force for a smooth diffeomorphism

For the derivative estimate in Section 12 only the existence of some
finite sup bound is needed. Use one fixed compact set containing every
difference of two points in the lifted image of the cube.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace ColdSheet.Three.Density

theorem force_periodic {K Y : Field} (hk : Periodic3 K) (hy : Lift Y) : Periodic3 (F K Y) := by
  intro x y h
  have ha := hy x y h
  have hb : proj (Y x) = proj (Y y) := by
    have hc := congrArg proj ha
    rw [proj_sub, proj_sub, h] at hc
    exact sub_left_injective hc
  exact integral_congr_ae (Eventually.of_forall fun p => hk _ _ (by rw [proj_sub, proj_sub, hb]))

lemma abs_det_neg (L : Mat) : |(-L).det| = |L.det| := by
  rw [← neg_one_smul ℝ L]
  change |LinearMap.det ((-1 : ℝ) • L.toLinearMap)| = _
  rw [LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma pullback_bound {K Y : Field} {l : ℝ} {D : Set E} (hl : 0 < l)
    (hy : ContDiff ℝ ∞ Y) (hinj : Function.Injective Y)
    (hdet : ∀ x, l ≤ (fderiv ℝ Y x).det)
    (hi : IntegrableOn K D) (x : E) (hx : ∀ y ∈ cube, x - Y y ∈ D) :
    Integrable (fun p => K (x - Y p)) dq ∧
    ‖∫ p, K (x - Y p) ∂dq‖ ≤ l⁻¹ * ∫ z in D, ‖K z‖ := by
  let f : Field := fun p => x - Y p
  let d : E → Mat := fun p => -(fderiv ℝ Y p)
  let w : Potential := fun p => |(d p).det|
  have hw (p : E) : l ≤ w p := by
    unfold w d; rw [abs_det_neg]
    exact (hdet p).trans (le_abs_self _)
  have hp (p : E) : 0 < w p := hl.trans_le (hw p)
  have hc : Continuous w :=
    (ContinuousLinearMap.continuous_det.comp (hy.continuous_fderiv (by simp)).neg).abs
  have hdf : ∀ p ∈ cube, HasFDerivWithinAt f (d p) cube p :=
    fun p _ => (((hy.differentiable (by simp) p).hasFDerivAt).const_sub x).hasFDerivWithinAt
  have hf : InjOn f cube := by
    intro p _ q _ h
    exact hinj (sub_right_injective (show x - Y p = x - Y q from h))
  have hs : f '' cube ⊆ D := image_subset_iff.mpr hx
  have hi' : IntegrableOn K (f '' cube) := hi.mono_set hs
  have hwK : Integrable (fun p => w p • K (f p)) (volume.restrict cube) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      isCompact_cube.measurableSet hdf hf K).mp hi'
  have hwK' : Integrable (fun p => w p • K (f p)) dq := hwK.mono_measure dq_le_cube
  have hwN : Integrable (fun p => w p * ‖K (f p)‖) (volume.restrict cube) := by
    simpa only [norm_smul, Real.norm_of_nonneg (hp _).le] using hwK.norm
  constructor
  · have h := hwK'.bdd_smul (φ := fun p => (w p)⁻¹) l⁻¹
      (hc.inv₀ (fun p => (hp p).ne')).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp p).le)]
        exact inv_anti₀ hl (hw p))
    exact h.congr (Eventually.of_forall fun p => inv_smul_smul₀ (hp p).ne' (K (f p)))
  · have hbound (p : E) : ‖K (f p)‖ ≤ l⁻¹ * (w p * ‖K (f p)‖) :=
      (le_inv_mul_iff₀ hl).mpr (mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _))
    have hpos : 0 ≤ᵐ[volume.restrict cube] fun p => w p * ‖K (f p)‖ :=
      Eventually.of_forall fun p => mul_nonneg (hp p).le (norm_nonneg _)
    have hcv : (∫ z in f '' cube, ‖K z‖) = ∫ p in cube, w p * ‖K (f p)‖ :=
      integral_image_eq_integral_abs_det_fderiv_smul volume isCompact_cube.measurableSet hdf hf
        (fun z => ‖K z‖)
    refine (norm_integral_le_of_norm_le ((hwN.mono_measure dq_le_cube).const_mul l⁻¹)
      (Eventually.of_forall hbound)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hl.le)
    exact (integral_mono_measure dq_le_cube hpos hwN).trans
      (hcv.symm.le.trans (integral_mono_measure (Measure.restrict_mono hs le_rfl)
        (Eventually.of_forall fun _ => norm_nonneg _) hi.norm))

theorem force_bounded {K Y : Field} {l : ℝ} (hk : Periodic3 K) (hi : Integrable K dq)
    (hl : 0 < l) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hinj : Function.Injective Y)
    (hdet : ∀ x, l ≤ (fderiv ℝ Y x).det) :
    ∃ B : ℝ, ∀ q, Absolute K Y q ∧ ‖F K Y q‖ ≤ B := by
  let D := (fun p : E × E => Y p.1 - Y p.2) '' (cube ×ˢ cube)
  have hD : IsCompact D := (isCompact_cube.prod isCompact_cube).image
    ((hc.continuous.comp continuous_fst).sub (hc.continuous.comp continuous_snd))
  have hK := (periodic_locally_integrable hk hi).integrableOn_isCompact hD
  refine ⟨l⁻¹ * ∫ z in D, ‖K z‖, fun q => ?_⟩
  have hr := proj_rep (proj q)
  have hq := congrArg proj (hy _ _ hr)
  rw [proj_sub, proj_sub, hr] at hq
  have he : proj (Y (rep (proj q))) = proj (Y q) := sub_left_injective hq
  have he' : (fun p => K (Y q - Y p)) = fun p => K (Y (rep (proj q)) - Y p) :=
    funext fun p => hk _ _ (by rw [proj_sub,proj_sub,he])
  unfold Absolute F
  rw [he']
  exact pullback_bound hl hc hinj hdet hK _ (fun y hy' =>
    ⟨(rep (proj q),y),⟨rep_mem _,hy'⟩,rfl⟩)

end ColdSheet.Three.Density
