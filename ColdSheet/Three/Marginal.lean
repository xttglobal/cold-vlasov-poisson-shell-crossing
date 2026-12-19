/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Force
import ColdSheet.Three.Volume
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Absolute continuity after crossing (Section 7.5)

Only the number of singular times matters here. No global injectivity, change
of variables with multiplicity, or bound on the inverse Jacobian is needed. -/
noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology
namespace ColdSheet.Three

/-- Pull a null set back through the regular points of a C¹ map. -/
theorem null_preimage_regular {f : Field} (hd : Differentiable ℝ f)
    (hc : Continuous (fderiv ℝ f)) {N : Set E} (hN : volume N = 0) :
    volume {q | f q ∈ N ∧ (fderiv ℝ f q).det ≠ 0} = 0 := by
  let S := {q | f q ∈ N ∧ (fderiv ℝ f q).det ≠ 0}
  refine measure_null_of_locally_null S ?_
  intro x hx
  let L := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hx.2
  have hstrict : HasStrictFDerivAt f (L : Mat) x := by
    rw [show (L : Mat) = fderiv ℝ f x from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Eventually.of_forall fun y => (hd y).hasFDerivAt) hc.continuousAt
  let e := hstrict.toOpenPartialHomeomorph f
  have he : (e : E → E) = f := rfl
  let D := S ∩ e.source
  have hu : D ∈ 𝓝[S] x :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source))
  refine ⟨D,hu,?_⟩
  have hn : volume (e '' D) = 0 := measure_mono_null (by
    rintro _ ⟨y,hy,rfl⟩
    exact hy.1.1) hN
  have hi : DifferentiableOn ℝ e.symm (e '' D) := by
    rintro _ ⟨y,hy,rfl⟩
    let M := (fderiv ℝ f y).toContinuousLinearEquivOfDetNeZero hy.1.2
    have hy' : HasFDerivAt e (M : Mat) (e.symm (e y)) := by
      rw [e.left_inv hy.2, he, show (M : Mat) = fderiv ℝ f y from
        ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
      exact (hd y).hasFDerivAt
    exact (e.hasFDerivAt_symm (e.map_source hy.2) hy').differentiableAt.differentiableWithinAt
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hi hn)
  exact fun y hy => ⟨e y, mem_image_of_mem _ hy, e.left_inv hy.2⟩

variable {X : Sheet} {T : ℝ} {I : Set ℝ}

theorem spatial_ac_of_det (hr : Regularity X I) {t : ℝ} (ht : t ∈ I)
    (hj : ∀ᵐ q ∂dq, J X t q ≠ 0) : spatial (law X t) ≪ torusVolume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hn
  have hA : Continuous (A X t) := hr.2.2.1.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have ha := dq_ac (null_preimage_regular (hr.2.1 t ht) hA (proj_null hs hn))
  rw [spatial_law hr ht, Measure.map_apply (f := fun q => proj (X.x t q))
    (continuous_proj.comp (hr.2.1 t ht).continuous).measurable hs]
  have he : ∀ᵐ q ∂dq, ¬(X.x t q ∈ proj ⁻¹' s ∧ (fderiv ℝ (X.x t) q).det ≠ 0) :=
    ae_iff.mpr (by simpa only [not_not] using ha)
  rw [← compl_mem_ae_iff]
  filter_upwards [he,hj] with q hq hjq
  exact fun hqs => hq ⟨hqs,hjq⟩

theorem ae_regular_of_null_times (hr : Regularity X (Icc 0 T))
    (hz : ∀ q, volume {t | t ∈ Icc 0 T ∧ J X t q = 0} = 0) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ q ∂dq, J X t q ≠ 0 := by
  by_cases hT : 0 ≤ T
  · have hm : Continuous (fun z : ℝ × E => J X (clampTime T z.1) z.2) :=
      ContinuousLinearMap.continuous_det.comp (continuous_on_clamp hT hr.2.2.1)
    have h' : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ q ∂dq, J X (clampTime T t) q ≠ 0 := by
      apply (Measure.ae_ae_comm (isClosed_eq hm continuous_const).measurableSet.compl).mpr
      apply Eventually.of_forall
      intro q
      rw [ae_restrict_iff' measurableSet_Icc]
      have hn : ∀ᵐ t, ¬(t ∈ Icc 0 T ∧ J X t q = 0) :=
        ae_iff.mpr (by simpa only [not_not] using hz q)
      filter_upwards [hn] with t ht hmem
      rw [clamp_eq hmem]
      exact fun hzero => ht ⟨hmem,hzero⟩
    filter_upwards [h',ae_restrict_mem measurableSet_Icc] with t ht hmem
    rwa [clamp_eq hmem] at ht
  · simp [Icc_eq_empty_of_lt (not_le.mp hT)]

theorem spatial_ac_of_subsingleton (hr : Regularity X (Icc 0 T))
    (hz : ∀ q, {t | t ∈ Icc 0 T ∧ J X t q = 0}.Subsingleton) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (law X t) ≪ torusVolume := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_regular_of_null_times hr (fun q => (hz q).measure_zero _)] with t ht hj
  exact spatial_ac_of_det hr ht hj

end ColdSheet.Three
