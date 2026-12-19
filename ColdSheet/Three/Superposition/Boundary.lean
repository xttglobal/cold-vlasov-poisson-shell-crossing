/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Law
import ColdSheet.Three.Superposition.Upper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration of the subsolution along the given Eulerian law. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Weak.SP

variable {L : Cost} {T a c ε d : ℝ} {g : Z → ℝ} {μ : Measure Z} [IsFiniteMeasure μ]
    {b : Z → Ambient}

theorem mass (hT : 0 < T) (hm : μ.map Prod.fst = volume.restrict (Icc 0 T)) :
    μ.real univ = T := by
  have h := congrArg (fun ρ : Measure ℝ => ρ.real univ) hm
  simpa [Measure.real, Measure.map_apply measurable_fst MeasurableSet.univ, Real.volume_Icc,
    hT.le] using h

lemma ramp_integral (hm : μ.map Prod.fst = volume.restrict (Icc 0 T)) (hd : 0 < d)
    (ha : 0 ≤ a) (ha' : a+d ≤ T) :
    Integrable (fun z : Z => deriv (ramp a d) z.1) μ ∧
    (∫ z, deriv (ramp a d) z.1 ∂μ) = 1 := by
  have hc := deriv_ramp_cont a d
  constructor
  · apply (integrable_map_measure hc.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [hm]
    exact hc.integrableOn_Icc
  rw [← integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,hm]
  exact deriv_ramp_mass hd ha ha'

lemma bound_gate (hd : 0 < d) (ht : 4*d ≤ T) (t : ℝ) : ‖gate T d t‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := gate_mem hd ht t
  rwa [Real.norm_eq_abs,abs_of_nonneg h₁]

lemma gate_integrable (hg : Integrable g μ) (hd : 0 < d) (ht : 4*d ≤ T) :
    Integrable (fun z : Z => gate T d z.1 * g z) μ :=
  hg.bdd_mul ((gate_smooth T d).continuous.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => bound_gate hd ht z.1)

lemma gate_integral_limit (hT : 0 < T) (hm : μ.map Prod.fst = volume.restrict (Icc 0 T))
    (hg : Integrable g μ) :
    Tendsto (fun d => ∫ z, gate T d z.1 * g z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, g z ∂μ)) := by
  have he : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T := by
    apply ae_of_ae_map measurable_fst.aemeasurable (p := fun t => t ∈ Ioo 0 T)
    rw [hm,← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) ?_ ?_ hg.norm ?_
  · filter_upwards [Ioc_mem_nhdsGT (show 0 < T/4 by positivity)] with d hd
    exact (gate_integrable hg hd.1 (by linarith only [hd.2])).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show 0 < T/4 by positivity)] with d hd
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bound_gate hd.1 (by linarith only [hd.2]) _)
  filter_upwards [he] with z hz
  simpa only [one_mul] using (gate_limit hz).mul_const (g z)

theorem integrated_upper (hT : 0 < T) (hm : μ.map Prod.fst = volume.restrict (Icc 0 T))
    (hb : Integrable b μ) (heq : Eqn T μ b) (hL : Nice L) (he : 0 < ε) (hd : 0 < d)
    (ht : 4*d ≤ T) (hg : SmoothUpper L T c ε d g) :
    c ≤ (∫ z, gate T d z.1 * L z (b z) ∂μ) + ε*T + 2*ε := by
  obtain ⟨D,hD,hs⟩ := hg.2.1
  have hp := test_probe hd ht hg.1 hD hs
  have hi : Integrable (fun z => L z (b z)) μ := hL.integrable hb measurable_id
  have h₁ := gate_integrable hi hd ht
  have h₂ := integrable_const (μ := μ) ε
  obtain ⟨ha,ha'⟩ := ramp_integral hm hd hd.le (by linarith only [ht,hd])
  obtain ⟨hb',hb''⟩ := ramp_integral hm hd (a := T-2*d) (by linarith only [ht,hd])
    (by linarith only [hd])
  have h := integral_mono (test_integrable hb hp)
    (((h₁.add h₂).add (ha.mul_const ε)).sub (hb'.mul_const (c-ε)))
    (fun z => hg.probe_le he hd ht z (b z))
  rw [heq _ hp,integral_sub' ((h₁.add h₂).add (ha.mul_const ε)) (hb'.mul_const (c-ε)),
    integral_add' (h₁.add h₂) (ha.mul_const ε),integral_add' h₁ h₂,integral_const,mass hT hm,
    smul_eq_mul,integral_mul_const,integral_mul_const,ha',hb''] at h
  linarith only [h]

theorem estimate (hT : 0 < T) (hm : μ.map Prod.fst = volume.restrict (Icc 0 T))
    (hb : Integrable b μ) (heq : Eqn T μ b) (hL : Nice L)
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ g, SmoothUpper L T c ε d g) :
    c ≤ ∫ z, L z (b z) ∂μ := by
  have hi : Integrable (fun z => L z (b z)) μ := hL.integrable hb measurable_id
  have hu (ε : ℝ) (he : 0 < ε) : c ≤ (∫ z, L z (b z) ∂μ) + ε*T + 2*ε := by
    apply ge_of_tendsto (((gate_integral_limit hT hm hi).add_const (ε*T)).add_const (2*ε))
    filter_upwards [Ioc_mem_nhdsGT (show 0 < T/4 by positivity),hupper ε he] with d hd hg
    exact integrated_upper hT hm hb heq hL he hd.1 (by linarith only [hd.2]) hg.choose_spec
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun ε => (∫ z, L z (b z) ∂μ) + ε*T + 2*ε) (𝓝[>] 0)
      (𝓝 ((∫ z, L z (b z) ∂μ) + 0*T + 2*0)) :=
    (tendsto_const_nhds.add (ht.mul_const T)).add (ht.const_mul 2)
  simpa only [zero_mul,mul_zero,add_zero] using ge_of_tendsto hh
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), c ≤ (∫ z, L z (b z) ∂μ) + ε*T + 2*ε from
      (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).mono hu)

end ColdSheet.Three.Weak.SP
