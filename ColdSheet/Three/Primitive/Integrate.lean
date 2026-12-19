/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Radius

/-! # Integration of the two parts of the observation estimate -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Weak
open Geometry

variable {N S R T β D : ℝ} {X : Sheet}

lemma integral_observation {g : E → ℝ} {U V : E → Mat}
    (hg : Integrable g dq) (hU : Integrable U dq)
    (hP : 0 ≤ N + S * (∫ u, g u ∂dq) + R)
    (hres : ∀ u, ‖U u - V u‖ ≤ N + S * g u)
    (hV : ∀ v : E, ‖v‖ = 1 → Integrable (fun u => V u v) dq ∧
      ‖∫ u, V u v ∂dq‖ ≤ R) :
    ‖∫ u, U u ∂dq‖ ≤ N + S * (∫ u, g u ∂dq) + R := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hP
  intro v hv
  rw [ContinuousLinearMap.integral_apply hU]
  obtain ⟨hi,hb⟩ := hV v hv
  refine (norm_le_norm_sub_add _ (∫ u, V u v ∂dq)).trans (add_le_add ?_ hb)
  have hu : Integrable (fun u => U u v) dq := (ContinuousLinearMap.apply ℝ E v).integrable_comp hU
  rw [← integral_sub hu hi]
  refine (norm_integral_le_of_norm_le ((integrable_const N).add (hg.const_mul S)) ?_).trans_eq ?_
  · refine Eventually.of_forall fun u => ?_
    have h := (U u - V u).le_of_opNorm_le (hres u) v
    rw [hv,mul_one] at h
    exact h
  · simp only [Pi.add_apply,integral_add (integrable_const N) (hg.const_mul S),
      integral_const,probReal_univ,one_smul,integral_const_mul]

lemma graded_full (hD : 0 < D) (hb : 0 < β) (hb' : β ≤ 1)
    (hr : Regularity X (Icc 0 T)) (hc : BallCount X (Icc 0 T) D) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ p : E, ∀ d ∈ Ioc (0:ℝ) 1,
      let g := fun z => graded β d (radii X r p p z)
      let μ := (volume.restrict (Icc 0 T)).prod dq
      Integrable g μ ∧ (∫ z, g z ∂μ) ≤ C*(1-Real.log d) := by
  let w : Window := ⟨0,0,0,0,0,0,0,0,0,fun _ => 0⟩
  have hw : w.interval T = Icc 0 T := by simp [Window.interval,Window.start,w]
  obtain ⟨C,hC,h⟩ := graded_radius_bound hD hb hb'
  specialize h w T X
  unfold winMeasure at h
  rw [hw] at h
  exact ⟨C,hC,fun r hv p => h hr hc r hv p p⟩

lemma observation_time (hT : 0 ≤ T) {U : ℝ → Mat} {g h : ℝ × E → ℝ}
    (hg : Integrable g ((volume.restrict (Icc 0 T)).prod dq))
    (hh : Integrable h ((volume.restrict (Icc 0 T)).prod dq))
    (hu : ∀ s ∈ Icc 0 T, Integrable (fun u => g (s,u)) dq →
      ‖U s‖ ≤ N + S * (∫ u, g (s,u) ∂dq) + R * ∫ u, h (s,u) ∂dq) :
    (∫ s in Icc 0 T, ‖U s‖) ≤ T*N + S * (∫ z, g z ∂(volume.restrict (Icc 0 T)).prod dq)
      + R * (∫ z, h z ∂(volume.restrict (Icc 0 T)).prod dq) := by
  let μ := volume.restrict (Icc 0 T)
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hi := hg.integral_prod_left.const_mul S
  have hj := hh.integral_prod_left.const_mul R
  have hc := integrable_const (μ := μ) N
  refine (integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg (U s))
    ((hc.add hi).add hj) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,hg.prod_right_ae] with s hs hi'
    exact hu s hs hi'
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun s => N + S*(∫ u, g (s,u) ∂dq)) (hc.add hi) hj,
      integral_add hc hi,integral_const_mul,integral_const_mul,integral_const,smul_eq_mul,
      integral_prod _ hg,integral_prod _ hh]
    simp only [μ,measureReal_restrict_apply_univ,Real.volume_real_Icc,sub_zero,max_eq_left hT]

end ColdSheet.Three.Weak
