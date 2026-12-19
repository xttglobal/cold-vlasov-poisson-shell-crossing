/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Base

/-! # The Euclidean cover and the flat unit torus -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three

@[simp] theorem proj_rep (q : Torus) : proj (rep q) = q := by
  funext i
  exact AddCircle.coe_equivIco

@[simp] theorem proj_zero : proj 0 = 0 := by
  funext i
  exact AddCircle.coe_zero 1

theorem proj_add (p q : E) : proj (p + q) = proj p + proj q := by
  funext i
  exact AddCircle.coe_add (1 : ℝ) (p i) (q i)

theorem proj_sub (p q : E) : proj (p - q) = proj p - proj q := by
  funext i
  exact AddCircle.coe_sub (1 : ℝ) (p i) (q i)

theorem continuous_proj : Continuous proj :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ i)

theorem measurable_rep : Measurable rep := by
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  exact measurable_pi_lambda _ fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))

instance isProbabilityMeasure_torusVolume : IsProbabilityMeasure torusVolume := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin 3 =>
    (volume : Measure UnitAddCircle)))

instance isProbabilityMeasure_dq : IsProbabilityMeasure dq :=
  Measure.isProbabilityMeasure_map measurable_rep.aemeasurable

theorem map_proj_dq : dq.map proj = torusVolume := by
  rw [dq, Measure.map_map continuous_proj.measurable measurable_rep,
    show proj ∘ rep = id from funext proj_rep, Measure.map_id]

def cube : Set E := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}

theorem rep_mem (q : Torus) : rep q ∈ cube := by
  intro i
  have h := (AddCircle.equivIco (1 : ℝ) 0 (q i)).property
  exact ⟨h.1, h.2.le.trans (zero_add 1).le⟩

theorem isCompact_cube : IsCompact cube := by
  have h : IsCompact {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have he : cube = WithLp.toLp 2 '' {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    ext q
    constructor
    · exact fun hq => ⟨q.ofLp, hq, rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  exact he.symm ▸ h.image (PiLp.continuous_toLp 2 _)

theorem ae_mem_cube : ∀ᵐ q ∂dq, q ∈ cube :=
  ae_map_iff measurable_rep.aemeasurable isCompact_cube.measurableSet |>.mpr
    (Filter.Eventually.of_forall rep_mem)

theorem td_nonneg (p q : E) : 0 ≤ td p q := Real.sqrt_nonneg _

theorem td_le_one (p q : E) : td p q ≤ 1 := by
  apply (Real.sqrt_le_iff).2
  refine ⟨zero_le_one, le_trans (Finset.sum_le_sum (g := fun _ => ((1:ℝ)/2)^2) ?_) ?_⟩
  · intro i _
    rw [dist_eq_norm]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ)
      (x := proj p i - proj q i) one_ne_zero
  · norm_num

theorem td_le_norm_sub (p q : E) : td p q ≤ ‖p - q‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2
  rw [dist_eq_norm]
  change ‖(p i : UnitAddCircle) - (q i : UnitAddCircle)‖ ≤ ‖p i - q i‖
  rw [← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

end ColdSheet.Three
