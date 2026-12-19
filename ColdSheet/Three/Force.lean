/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Regular
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability and absolute convergence on a sheet

The exceptional set may depend on the label. Interchange the quantifiers only
for the measurable condition that the integral of the kernel norm is finite. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal ContDiff
namespace ColdSheet.Three

variable {X : Sheet} {I : Set ℝ} {T : ℝ} {K : Field} {Γ : Potential}

theorem IsGreen.measurable (h : IsGreen Γ K) : Measurable K := by
  have hD : Measurable (gradient Γ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ Γ)
  have he : K = {x | proj x = 0}.piecewise (fun _ => K 0) (fun x => -gradient Γ x) := by
    funext x
    by_cases hx : proj x = 0
    · simp only [Set.piecewise, mem_setOf_eq, if_pos hx]
      exact h.2.1 x 0 (hx.trans proj_zero.symm)
    · simp only [Set.piecewise, mem_setOf_eq, if_neg hx]
      exact (h.2.2.2.2.2.2.1 x hx).2
  rw [he]
  exact Measurable.piecewise (isClosed_eq continuous_proj continuous_const).measurableSet
    measurable_const hD.neg

theorem spatial_law (hr : Regularity X I) {t : ℝ} (ht : t ∈ I) :
    spatial (law X t) = dq.map (fun q => proj (X.x t q)) :=
  Measure.map_map measurable_fst (continuous_phaseMap hr ht).measurable

theorem kernel_on_sheet (hp : Periodic3 K) (X : Sheet) (t : ℝ) (q p : E) :
    K (rep (proj (X.x t q)) - rep (proj (X.x t p))) = K (X.x t q - X.x t p) := by
  apply hp
  rw [proj_sub, proj_rep, proj_rep, proj_sub]

theorem fieldAt_law (hp : Periodic3 K) (hm : Measurable K) (hr : Regularity X I)
    {t : ℝ} (ht : t ∈ I) (q : E) :
    fieldAt K (law X t) (proj (X.x t q)) = F K (X.x t) q := by
  rw [fieldAt, spatial_law hr ht]
  refine (integral_map (f := fun y => K (rep (proj (X.x t q)) - rep y))
    (continuous_proj.comp (hr.2.1 t ht).continuous).measurable.aemeasurable
    (hm.comp (measurable_const.sub measurable_rep)).aestronglyMeasurable).trans ?_
  exact integral_congr_ae (Eventually.of_forall (kernel_on_sheet hp X t q))

theorem measurableSet_integrable_param {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {f : α → β → E} (hf : Measurable (uncurry f)) :
    MeasurableSet {x | Integrable (f x) μ} := by
  have h : ∀ x, AEStronglyMeasurable (f x) μ := fun x =>
    (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  simp only [Integrable, h, true_and, hasFiniteIntegral_iff_enorm]
  exact measurableSet_lt hf.enorm.lintegral_prod_right' measurable_const

/-- Extend the position and velocity by constant endpoint values outside the interval. -/
def clampTime (T t : ℝ) := max 0 (min t T)
theorem clamp_mem (hT : 0 ≤ T) (t : ℝ) : clampTime T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
theorem clamp_eq {t : ℝ} (ht : t ∈ Icc 0 T) : clampTime T t = t := by
  rw [clampTime, min_eq_left ht.2, max_eq_right ht.1]
theorem continuous_clampTime (T : ℝ) : Continuous (clampTime T) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem continuous_on_clamp {G : Type*} [TopologicalSpace G] {f : ℝ → E → G}
    (hT : 0 ≤ T) (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    Continuous (fun z : ℝ × E => f (clampTime T z.1) z.2) :=
  hf.comp_continuous (((continuous_clampTime T).comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨clamp_mem hT z.1, mem_univ _⟩)

theorem measurable_kernel_pair (hm : Measurable K) (hT : 0 ≤ T)
    (hr : Regularity X (Icc 0 T)) :
    Measurable (fun z : (ℝ × E) × E =>
      K (X.x (clampTime T z.1.1) z.1.2 - X.x (clampTime T z.1.1) z.2)) := by
  have hx := (continuous_on_clamp hT (regularity_continuousOn_x hr)).measurable
  exact hm.comp ((hx.comp measurable_fst).sub
    (hx.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))

theorem ae_absolute (hm : Measurable K) (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (he : SheetEq K X (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ q ∂dq, Absolute K (X.x t) q := by
  have h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ q ∂dq,
      Absolute K (X.x (clampTime T t)) q := by
    apply (Measure.ae_ae_comm _).mpr
    · apply Eventually.of_forall
      intro q
      filter_upwards [ae_restrict_mem measurableSet_Icc, he q] with t ht heq
      rw [clamp_eq ht]
      exact heq.1
    · exact measurableSet_integrable_param (μ := dq) (f := fun z : ℝ × E => fun p =>
        K (X.x (clampTime T z.1) z.2 - X.x (clampTime T z.1) p)) (measurable_kernel_pair hm hT hr)
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with t ha ht
  rwa [clamp_eq ht] at ha

theorem law_absolute (hp : Periodic3 K) (hm : Measurable K) (hT : 0 ≤ T)
    (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z ∂law X t,
      Integrable (fun y => K (rep z.1 - rep y)) (spatial (law X t)) := by
  filter_upwards [ae_absolute hm hT hr he, ae_restrict_mem measurableSet_Icc] with t ha ht
  haveI := law_prob hr ht
  haveI : IsFiniteMeasure (spatial (law X t)) := by unfold spatial; infer_instance
  apply (ae_map_iff (continuous_phaseMap hr ht).measurable.aemeasurable ?_).mpr
  · filter_upwards [ha] with q hq
    rw [spatial_law hr ht]
    apply (integrable_map_measure (hm.comp (measurable_const.sub measurable_rep)).aestronglyMeasurable
      (continuous_proj.comp (hr.2.1 t ht).continuous).measurable.aemeasurable).mpr
    exact hq.congr (Eventually.of_forall fun p => (kernel_on_sheet hp X t q p).symm)
  · exact measurableSet_integrable_param (μ := spatial (law X t))
      (f := fun z : Phase => fun y => K (rep z.1 - rep y))
      (hm.comp ((measurable_rep.comp (measurable_fst.comp measurable_fst)).sub
        (measurable_rep.comp measurable_snd)))

end ColdSheet.Three
