/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Cost
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.UrysohnsLemma

/-! Continuous time marginals are determined by the occupancy law. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace ColdSheet.Three.Weak.SP

variable {T : ℝ}

private lemma time_tests (hT : 0 < T) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (he : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
      (∫ t in Icc 0 T, w t * p t) = ∫ t in Icc 0 T, w t * q t) :
    EqOn p q (Icc 0 T) := by
  obtain ⟨χ,hχ,_,hχs,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := 0) (b := T)) isClosed_empty (disjoint_empty _)
  let d := fun t => p t - q t
  let w := fun t => χ t * d (clampTime T t)
  have hd : ContinuousOn d (Icc 0 T) := hp.sub hq
  have hw : Continuous w := χ.continuous.mul
    (hd.comp_continuous (continuous_clampTime T) (clamp_mem hT.le))
  have hws : HasCompactSupport w :=
    HasCompactSupport.mul_right (f' := d ∘ clampTime T) hχs
  have h0 : (∫ t in Icc 0 T, d t * d t) = 0 := by
    have hwd : EqOn (fun t => d t * d t) (fun t => w t * p t - w t * q t) (Icc 0 T) := by
      intro t ht
      dsimp [w,d]
      rw [clamp_eq ht,show χ t = 1 from hχ ht,one_mul,← mul_sub]
    erw [setIntegral_congr_fun measurableSet_Icc hwd,
      integral_sub ((hw.continuousOn.mul hp).integrableOn_Icc)
        ((hw.continuousOn.mul hq).integrableOn_Icc),he w hw hws,sub_self]
  have hd0 := (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg (d t))
    (hd.mul hd).integrableOn_Icc).mp h0
  have ha : p =ᵐ[volume.restrict (Icc 0 T)] q := by
    filter_upwards [hd0] with t ht
    exact sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero ht)
  exact Measure.eqOn_of_ae_eq ha hp hq (by rw [interior_Icc,closure_Ioo hT.ne])

private lemma prod_support {f : Ambient → ℝ} (hs : HasCompactSupport f)
    {w : ℝ → ℝ} (hw : HasCompactSupport w) :
    HasCompactSupport (fun z : Z => w z.1 * f z.2) := by
  refine (hw.isCompact.prod hs.isCompact).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _)))
  intro z hz
  have hn : w z.1 * f z.2 ≠ 0 := hz
  exact ⟨subset_closure (show z.1 ∈ support w from left_ne_zero_of_mul hn),
    subset_closure (show z.2 ∈ support f from right_ne_zero_of_mul hn)⟩

theorem marginal (hT : 0 < T) {ν : ℝ → Measure Ambient}
    (hp : ∀ t ∈ Icc 0 T, IsProbabilityMeasure (ν t))
    (hn : ∀ f : Ambient → ℝ, Continuous f → HasCompactSupport f →
      ContinuousOn (fun t => ∫ z, f z ∂ν t) (Icc 0 T))
    {πp : Measure (ATPath T)} [IsProbabilityMeasure πp]
    (he : ∀ f : Z → ℝ, Continuous f → HasCompactSupport f →
      (∫ η, (∫ t in Icc 0 T, f (t,read hT η t)) ∂πp) =
        ∫ t in Icc 0 T, ∫ z, f (t,z) ∂ν t) :
    ∀ t ∈ Icc 0 T, πp.map (fun η => read hT η t) = ν t := by
  intro t ht
  haveI := hp t ht
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  erw [integral_map (measurable_read hT _).aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨M,hM⟩ := (f.hasCompactSupport.isCompact_range f.continuous).exists_bound_of_continuousOn
    continuousOn_id
  have hf (x) : ‖f x‖ ≤ M := hM _ (mem_range_self x)
  have hc : Continuous (fun r => ∫ η, f (read hT η r) ∂πp) := by
    refine continuous_iff_continuousAt.mpr fun r => ?_
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun s =>
        (f.continuous.measurable.comp (measurable_read hT s)).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun η => hf _)
      (integrable_const _)
      (Eventually.of_forall fun η => (f.continuous.comp (continuous_read hT η)).tendsto r)
  apply time_tests hT hc.continuousOn (hn f f.continuous f.hasCompactSupport) _ ht
  intro w hw hws
  let F : Z → ℝ := fun z => w z.1 * f z.2
  have hF : Continuous F := (hw.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  have hFs : HasCompactSupport F := prod_support f.hasCompactSupport hws
  have hsv := he F hF hFs
  have hi : Integrable (uncurry (fun η s => F (s,read hT η s)))
      (πp.prod (volume.restrict (Icc 0 T))) := by
    have hc' := (continuous_clampTime T).subtype_mk (clamp_mem hT.le)
    have heval : Continuous (uncurry (fun η s => F (s,read hT η s))) :=
      hF.comp (continuous_snd.prodMk
        (continuous_eval.comp (continuous_fst.prodMk (hc'.comp continuous_snd))))
    obtain ⟨L,hL⟩ := (hFs.isCompact_range hF).exists_bound_of_continuousOn continuousOn_id
    exact Integrable.of_bound heval.aestronglyMeasurable L (Eventually.of_forall
      fun x => hL _ (mem_range_self (x.2,read hT x.1 x.2)))
  rw [integral_integral_swap hi] at hsv
  simpa only [F,integral_const_mul] using hsv

end ColdSheet.Three.Weak.SP
