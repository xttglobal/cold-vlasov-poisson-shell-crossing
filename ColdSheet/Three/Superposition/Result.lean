/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Boundary
import ColdSheet.Three.Superposition.Subsolution

/-! A weak solution obeys every lower bound on the action of driven paths. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Weak.SP

lemma action_le_penalized {T : ℝ} (hT : 0 < T) {L : Cost} (hL : Nice L)
    {e : ℝ} (he : 0 ≤ e) {γ : ATPath T} {u : ℝ → Ambient} (hu : Driven hT γ u) :
    Action hT L γ u ≤ Action hT (penalize L e) γ u := by
  have hi : Integrable (fun t => L (t,read hT γ t) (u t)) (volume.restrict (Icc 0 T)) :=
    hL.integrable hu.1 (continuous_id.prodMk (continuous_read hT γ)).measurable
  exact integral_mono hi (hi.add (hu.1.norm.const_mul e)) fun t =>
    le_add_of_nonneg_right (mul_nonneg he (norm_nonneg (u t)))

theorem dual_of_eqn {T : ℝ} (hT : 0 < T) {μ : Measure Z} [IsFiniteMeasure μ]
    {b : Z → Ambient} (hm : μ.map Prod.fst = volume.restrict (Icc 0 T))
    (hbm : Measurable b) (hb : Integrable b μ) (he : Eqn T μ b) : Dual hT μ b := by
  intro L hL c hc
  obtain ⟨a,M,R,hbound⟩ := hL.bounds
  have hi : Integrable (fun z => L z (b z)) μ := hL.integrable hb measurable_id
  have hp (e : ℝ) (he' : 0 < e) :
      c ≤ (∫ z, L z (b z) ∂μ) + e * (∫ z, ‖b z‖ ∂μ) := by
    have hn := penalize_nice hL he'.le
    have hl : ∀ γ u, Driven hT γ u → c ≤ Action hT (penalize L e) γ u :=
      fun γ u hu => (hc γ u hu).trans (action_le_penalized hT hL he'.le hu)
    have h := estimate hT hm hb he hn (fun _ hε =>
      subsolution hn (penalize_bounds hbound he'.le) (add_pos_of_nonneg_of_pos hbound.1 he')
        hT hl hε)
    unfold penalize at h
    rwa [integral_add hi (hb.norm.const_mul e),integral_const_mul] at h
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (ht.mul_const (∫ z, ‖b z‖ ∂μ)).const_add (∫ z, L z (b z) ∂μ)
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  simpa only [zero_mul,add_zero] using ge_of_tendsto hlim (hpos.mono hp)

end ColdSheet.Three.Weak.SP
