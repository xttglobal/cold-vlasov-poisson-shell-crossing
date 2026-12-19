/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Defs
import ColdSheet.Three.Torus
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform bounds and joint continuity for lifted sheets -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace ColdSheet.Three
variable {X : Sheet} {I : Set ℝ} {a b : ℝ}

@[simp] theorem td_self (q : E) : td q q = 0 := by simp [td, torusDist]

theorem LipVelocity.joint (h : LipVelocity X I) :
    ∃ L : ℝ≥0, LipschitzOnWith L (Function.uncurry X.v) (I ×ˢ univ) := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨⟨L + L, add_nonneg hL hL⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  rw [dist_eq_norm]
  refine (h s.1 hs.1 t.1 ht.1 s.2 t.2).trans ?_
  change _ ≤ (L + L) * max (dist s.1 t.1) (dist s.2 t.2)
  rw [add_mul, ← mul_add, Real.dist_eq, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _)
    ((td_le_norm_sub _ _).trans (le_max_right _ _))) hL

theorem regularity_continuousOn_v (h : Regularity X I) :
    ContinuousOn (Function.uncurry X.v) (I ×ˢ univ) :=
  h.2.2.2.joint.choose_spec.continuousOn

theorem velocity_bounded (h : Regularity X (Icc a b)) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc a b, ∀ q, ‖X.v t q‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    ((regularity_continuousOn_v h).mono (prod_mono_right (subset_univ _)))
  refine ⟨C.toNNReal, fun t ht q => ?_⟩
  rw [(h.1 t ht).2.1 q (rep (proj q)) (proj_rep _).symm]
  exact (hC (t, rep (proj q)) ⟨ht, rep_mem _⟩).trans (Real.le_coe_toNNReal C)

theorem position_lip_time (h : Regularity X (Icc a b)) :
    ∃ C : ℝ≥0, ∀ q, LipschitzOnWith C (fun s => X.x s q) (Icc a b) := by
  obtain ⟨C,hC⟩ := velocity_bounded h
  exact ⟨C, fun q => (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (h.1 t ht).2.2 q) (fun t ht => hC t ht q)⟩

theorem regularity_continuousOn_x (h : Regularity X (Icc a b)) :
    ContinuousOn (Function.uncurry X.x) (Icc a b ×ˢ univ) := by
  obtain ⟨C,hC⟩ := position_lip_time h
  rintro ⟨t,q⟩ ht
  let g (z : ℝ × E) := C * dist z.1 t + dist (X.x t z.2) (X.x t q)
  have hcont : Continuous g :=
    (continuous_const.mul (continuous_fst.dist continuous_const)).add
      (((h.2.1 t ht.1).continuous.comp continuous_snd).dist continuous_const)
  have hg : Tendsto g (𝓝[Icc a b ×ˢ (univ : Set E)] (t,q)) (𝓝 0) := by
    simpa [g] using hcont.continuousWithinAt
      (s := Icc a b ×ˢ (univ : Set E)) (x := (t,q)) |>.tendsto
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ hg)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (dist_triangle (X.x z.1 z.2) (X.x t z.2) (X.x t q)).trans
    (add_le_add (hC z.2 |>.dist_le_mul z.1 hz.1 t ht.1) le_rfl)

def phaseMap (X : Sheet) (t : ℝ) (q : E) : Phase := (proj (X.x t q), X.v t q)

theorem continuous_phaseMap (h : Regularity X I) {t : ℝ} (ht : t ∈ I) :
    Continuous (phaseMap X t) := by
  refine (continuous_proj.comp (h.2.1 t ht).continuous).prodMk ?_
  exact (regularity_continuousOn_v h).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)

theorem continuousOn_phaseMap (h : Regularity X I) (q : E) :
    ContinuousOn (fun t => phaseMap X t q) I := by
  have hpos : ContinuousOn (fun t => X.x t q) I :=
    fun t ht => ((h.1 t ht).2.2 q).continuousWithinAt
  exact (continuous_proj.comp_continuousOn hpos).prodMk
    ((regularity_continuousOn_v h).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, mem_univ _⟩))

theorem law_prob (h : Regularity X I) {t : ℝ} (ht : t ∈ I) :
    IsProbabilityMeasure (law X t) :=
  Measure.isProbabilityMeasure_map (continuous_phaseMap h ht).measurable.aemeasurable

theorem law_narrow (h : Regularity X I) : Narrow (law X) I := by
  rintro f hf ⟨C,hC⟩
  have hcont : ContinuousOn (fun t => ∫ q, f (phaseMap X t q) ∂dq) I := by
    apply continuousOn_of_dominated (bound := fun _ => C)
    · exact fun t ht => (hf.comp (continuous_phaseMap h ht)).aestronglyMeasurable
    · exact fun t _ => Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC _
    · exact integrable_const _
    · exact Eventually.of_forall fun q => hf.comp_continuousOn (continuousOn_phaseMap h q)
  exact hcont.congr fun t ht => integral_map (continuous_phaseMap h ht).measurable.aemeasurable
    hf.aestronglyMeasurable

theorem law_initial {φ : Potential} (h : Initial φ X) : law X 0 = initialLaw φ := by
  rw [law, h.1, h.2]
  rfl

end ColdSheet.Three
