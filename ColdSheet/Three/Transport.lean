/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Pullback
import ColdSheet.Three.Trajectories

/-! # From the Lagrangian equation to distributional Vlasov–Poisson -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology NNReal ContDiff
namespace ColdSheet.Three
variable {X : Sheet} {T : ℝ} {K : Field} {ψ : Test} {d : ℝ → Phase → Tangent}

theorem TestOn.meas_term (hψ : TestOn ψ T) (hd : MeasOnTime T d) :
    MeasOnTime T (term ψ d) := by
  have hD : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by simp)
  exact ContinuousLinearMap.measurable_apply₂.comp
    ((hD.measurable.comp (((continuous_clampTime T).measurable.comp measurable_fst).prodMk
      ((measurable_rep.comp measurable_snd.fst).prodMk measurable_snd.snd))).prodMk hd)

theorem TestOn.term_bound (hψ : TestOn ψ T) (hr : Regularity X (Icc 0 T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ q, ∀ u : Tangent,
      ‖fderiv ℝ ψ (t,rep (proj (X.x t q)),X.v t q) u‖ ≤ C * ‖u‖ := by
  obtain ⟨M,hM⟩ := velocity_bounded hr
  have hc := isCompact_Icc (a := (0:ℝ)) (b := T) |>.prod
    (isCompact_cube.prod (isCompact_closedBall (0:E) (M:ℝ)))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (hψ.1.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht q u => ?_⟩
  have hv : X.v t q ∈ Metric.closedBall 0 (M:ℝ) := mem_closedBall_zero_iff.mpr (hM t ht q)
  let z : Tangent := (t, rep (proj (X.x t q)), X.v t q)
  have hz : z ∈ Icc (0:ℝ) T ×ˢ cube ×ˢ Metric.closedBall (0:E) (M:ℝ) :=
    ⟨ht, rep_mem (proj (X.x t q)), hv⟩
  have hD : ‖fderiv ℝ ψ z‖ ≤ max C 0 := (hC z hz).trans (le_max_left C 0)
  exact (fderiv ℝ ψ z).le_of_opNorm_le hD u

theorem integrable_transport_term (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hψ : TestOn ψ T) (hd : MeasOnTime T d) {B : ℝ}
    (hb : ∀ q, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖d t (phaseMap X t q)‖ ≤ B) :
    Integrable (pull X (term ψ d)) (labelsTime T) := by
  obtain ⟨C,hC,hD⟩ := hψ.term_bound hr
  apply pull_integrable hT hr (hψ.meas_term hd) (C := C*B)
  intro q
  filter_upwards [ae_restrict_mem measurableSet_Icc, hb q] with t ht huv
  exact (hD t ht q _).trans (mul_le_mul_of_nonneg_left huv hC)

theorem drift_bound (hp : Periodic3 K) (hm : Measurable K)
    (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T)) :
    ∃ C : ℝ, ∀ q, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖driftVelocity K X t (phaseMap X t q)‖ ≤ C := by
  obtain ⟨C,hC⟩ := velocity_lip_time hr.2.2.2
  refine ⟨C, fun q => ?_⟩
  filter_upwards [ae_interior 0 T, he q] with t ht hq
  have h := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) (hC q)
  rw [hq.2.deriv] at h
  simp only [driftVelocity, phaseMap, fieldAt_law hp hm hr (Ioo_subset_Icc_self ht),
    Prod.norm_def, norm_zero]
  exact max_le C.coe_nonneg (max_le C.coe_nonneg h)

theorem weak_of_regular (hp : Periodic3 K) (hm : Measurable K) (hT : 0 ≤ T)
    (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T)) :
    WeakSolution K (law X) T := by
  refine ⟨fun _ => law_prob hr, law_narrow hr, law_moment hT hr,
    law_absolute hp hm hT hr he, ?_⟩
  intro ψ hψ
  have ha : MeasOnTime T driftTime := measurable_const
  have hb : MeasOnTime T driftSpace :=
    measurable_const.prodMk (measurable_snd.snd.prodMk measurable_const)
  have hc : MeasOnTime T (driftVelocity K X) := measurable_const.prodMk
    (measurable_const.prodMk (measurable_field_law hm hT hr))
  have ia := integrable_transport_term hT hr hψ ha
    (B := ‖((1,0,0) : Tangent)‖) (fun _ => Eventually.of_forall fun _ => le_rfl)
  obtain ⟨M,hM⟩ := velocity_bounded hr
  have ib := integrable_transport_term hT hr hψ hb (B := M) (by
    intro q
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [driftSpace,phaseMap,Prod.norm_def,norm_zero]
    exact max_le M.coe_nonneg (max_le (hM t ht q) M.coe_nonneg))
  obtain ⟨C,hC⟩ := drift_bound hp hm hr he
  have ic := integrable_transport_term hT hr hψ hc hC
  refine ⟨intTerm_of_pull hr (hψ.meas_term ha) ia, intTerm_of_pull hr (hψ.meas_term hb) ib,
    intTerm_of_pull hr (hψ.meas_term hc) ic, ?_⟩
  have hmeas : MeasOnTime T (transport K X ψ) :=
    Measurable.add (Measurable.add (hψ.meas_term ha) (hψ.meas_term hb)) (hψ.meas_term hc)
  refine (law_swap hr hmeas ((ia.add ib).add ic)).trans ?_
  simp only [orbit_integral_zero hp hm hr he hT hψ, integral_zero]

end ColdSheet.Three
