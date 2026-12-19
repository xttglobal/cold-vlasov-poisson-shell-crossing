/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Integrable
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The space-time law of a narrowly continuous probability curve. -/
noncomputable section
open MeasureTheory Set Function Filter ProbabilityTheory
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {T : ℝ} {ν : ℝ → Measure Ambient} {b : Z → Ambient}

def Narrowly (T : ℝ) (ν : ℝ → Measure Ambient) : Prop :=
  ∀ f : Ambient → ℝ, Continuous f → HasCompactSupport f →
    ContinuousOn (fun t => ∫ z, f z ∂ν t) (Icc 0 T)

lemma narrow_measurable (hT : 0 < T) (hp : ∀ t ∈ Icc 0 T, IsProbabilityMeasure (ν t))
    (hn : Narrowly T ν) : Measurable (fun t => ν (clampTime T t)) := by
  let ρ := fun t => ν (clampTime T t)
  haveI hprob : ∀ t, IsProbabilityMeasure (ρ t) := fun t => hp _ (clamp_mem hT.le t)
  change Measurable ρ
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  change IsOpen U at hU
  apply LowerSemicontinuous.measurable
  intro t r hr
  obtain ⟨K,hKU,hK,hK'⟩ : ∃ K ⊆ U, IsCompact K ∧ r < ρ t K :=
    MeasurableSet.exists_lt_isCompact_of_ne_top hU.measurableSet (by simp) hr
  obtain ⟨f,hf,hU',hs,hf'⟩ := exists_continuous_one_zero_of_isCompact
    hK hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKU)
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ := ρ t) hs).measure_le_integral
    (Eventually.of_forall fun x => (hf' x).1) (s := K) (fun x hx => (hf hx).ge)
  have hc : Continuous (fun s => ENNReal.ofReal (∫ x, f x ∂ρ s)) :=
    ENNReal.continuous_ofReal.comp ((hn _ f.continuous hs).comp_continuous
      (continuous_clampTime T) (clamp_mem hT.le))
  filter_upwards [(hc.tendsto t).eventually (lt_mem_nhds (hK'.trans_le hi))] with s h
  exact lt_of_lt_of_le h (integral_le_measure (fun x _ => (hf' x).2)
    (fun x hx => (hU' hx).le))

def Eqn (T : ℝ) (μ : Measure Z) (b : Z → Ambient) : Prop :=
  ∀ ψ : ATTest, ATTestOn ψ T → (∫ z, fderiv ℝ ψ z (1,b z) ∂μ) = 0

lemma test_compact {ψ : ATTest} (h : ATTestOn ψ T) : HasCompactSupport ψ := by
  obtain ⟨_,a,c,R,_,_,_,hs⟩ := h
  refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := c) |>.prod
    (isCompact_closedBall (0 : Ambient) R)) ?_
  intro z hz
  by_contra hh
  obtain ⟨ht,hx⟩ := hs z.1 z.2 hh
  exact hz ⟨ht,by simpa using hx⟩

lemma test_integrable {μ : Measure Z} [IsFiniteMeasure μ] (hb : Integrable b μ)
    {ψ : ATTest} (hψ : ATTestOn ψ T) :
    Integrable (fun z => fderiv ℝ ψ z (1,b z)) μ := by
  have hD := hψ.1.continuous_fderiv (by simp)
  obtain ⟨C,hC,hb'⟩ := bounded_compact hD ((test_compact hψ).fderiv ℝ)
  have h : Integrable (fun z => ((1:ℝ),b z)) μ := (integrable_const _).prodMk hb
  refine (h.norm.const_mul C).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hD.aestronglyMeasurable.prodMk h.aestronglyMeasurable)
  exact Eventually.of_forall fun z => (fderiv ℝ ψ z).le_of_opNorm_le (hb' z) _

theorem space_time (hT : 0 < T) (hbm : Measurable b)
    (hp : ∀ t ∈ Icc 0 T, IsProbabilityMeasure (ν t)) (hn : Narrowly T ν)
    (he : ∀ ψ : ATTest, ATTestOn ψ T →
      (∫ t in Icc 0 T, ∫ z, fderiv ℝ ψ (t,z) (1,b (t,z)) ∂ν t) = 0)
    (hi : (∫⁻ t in Icc 0 T, ∫⁻ z, ‖b (t,z)‖ₑ ∂ν t) < ∞) :
    ∃ μ : Measure Z, IsFiniteMeasure μ ∧ μ.map Prod.fst = volume.restrict (Icc 0 T) ∧
      Integrable b μ ∧ Eqn T μ b ∧
      ∀ f : Z → ℝ, Integrable f μ →
        (∫ z, f z ∂μ) = ∫ t in Icc 0 T, ∫ z, f (t,z) ∂ν t := by
  let κ : Kernel ℝ Ambient := ⟨fun t => ν (clampTime T t),narrow_measurable hT hp hn⟩
  haveI : IsMarkovKernel κ := ⟨fun t => hp _ (clamp_mem hT.le t)⟩
  let μ := (volume.restrict (Icc 0 T)) ⊗ₘ κ
  have hk (t) (ht : t ∈ Icc 0 T) : κ t = ν t :=
    congrArg ν (clamp_eq ht)
  have hb : Integrable b μ := by
    refine ⟨hbm.aestronglyMeasurable,?_⟩
    change (∫⁻ z, ‖b z‖ₑ ∂μ) < ∞
    rw [Measure.lintegral_compProd hbm.enorm]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hk t ht]
  have hI (f : Z → ℝ) (hf : Integrable f μ) :
      (∫ z, f z ∂μ) = ∫ t in Icc 0 T, ∫ z, f (t,z) ∂ν t := by
    rw [Measure.integral_compProd hf]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hk t ht]
  refine ⟨μ,inferInstance,Measure.fst_compProd _ _,hb,?_,hI⟩
  intro ψ hψ
  exact (hI _ (test_integrable hb hψ)).trans (he ψ hψ)

end ColdSheet.Three.Weak.SP
