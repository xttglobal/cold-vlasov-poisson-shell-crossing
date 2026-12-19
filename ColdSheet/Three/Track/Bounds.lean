/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Oscillation
import ColdSheet.Three.Density.Contrast
import ColdSheet.Three.Geometry.Det

/-! Uniform constants for the slowly varying part, on the fixed compact
time interval of the wave construction. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ φ : Potential} {K : Field} {T U : ℝ} {X : Sheet}

lemma bounded_family {G : Type*} [NormedAddCommGroup G] {Y : ℝ → E → G}
    (ht : U < T) (hc : ContinuousOn (Function.uncurry Y) (Ico 0 T ×ˢ univ))
    (hp : ∀ s ∈ Ico 0 T, Periodic3 (Y s)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 U, ∀ q, ‖Y s q‖ ≤ M := by
  have hsub := prod_mono (show Icc 0 U ⊆ Ico 0 T from Icc_subset_Ico_right ht) (subset_univ cube)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro s hs q
  rw [hp s (Icc_subset_Ico_right ht hs) q (rep (proj q)) (proj_rep _).symm]
  exact (hM (s,rep (proj q)) ⟨hs,rep_mem _⟩).trans (le_max_left _ _)

lemma compact_floor (hX : Classical K φ X (Ico 0 T)) (ht : U < T) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc 0 U, ∀ q, d ≤ J X s q := by
  have hs : Icc 0 U ⊆ Ico 0 T := Icc_subset_Ico_right ht
  have hc : ContinuousOn (Function.uncurry (J X)) (Icc 0 U ×ˢ cube) :=
    Geometry.jac_smooth.continuous.comp_continuousOn
      (hX.1.continuous_A.mono (prod_mono hs (subset_univ cube)))
  obtain ⟨d,hd,hb⟩ := (isCompact_Icc.prod isCompact_cube).exists_forall_le' hc
    (fun z hz => hX.2 _ (hs hz.1) _)
  refine ⟨d,hd,?_⟩
  intro s h q
  have hp : Periodic3 (J X s) := (hX.1.2.1 _ (hs h)).1.jac_periodic
  rw [hp q (rep (proj q)) (proj_rep _).symm]
  exact hb (s,rep (proj q)) ⟨h,rep_mem _⟩

lemma wave_bounds (hg : IsGreen Γ K) (hX : Classical K φ X (Ico 0 T)) (ht : U < T)
    {D V B : ℝ → Field}
    (hd : ContinuousOn (Function.uncurry D) (Ico 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ico 0 T ×ˢ univ))
    (hb : ContDiffOn ℝ ∞ (Function.uncurry B) (Ico 0 T ×ˢ univ))
    (hp : ∀ s ∈ Ico 0 T, Periodic3 (D s) ∧ Periodic3 (V s) ∧ Periodic3 (B s)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s ∈ Icc 0 U, ∀ i l,
      (∀ q, ‖model i l (A X s) (D s) q‖ ≤ M) ∧
      (∀ q, ‖model i l (DV X s) (V s) q‖ ≤ M) ∧
      (∀ q, ‖model i l (accelDeriv K X s) (B s) q‖ ≤ M) ∧
      (∀ q, ‖B s q‖ ≤ M) ∧ (∀ q, ‖fderiv ℝ (B s) q‖ ≤ M) ∧
      (∀ p q, ‖accelDeriv K X s p - accelDeriv K X s q‖ ≤ M * td p q) ∧
      (∀ p q, ‖B s p - B s q‖ ≤ M * td p q) := by
  have hf : ContDiffOn ℝ ∞ (Function.uncurry (accelDeriv K X)) (Ico 0 T ×ˢ univ) :=
    smooth_label_derivative (u := fun s => F K (X.x s)) hX.1.smooth_force
  have hpf (s) (hs : s ∈ Ico 0 T) : Periodic3 (accelDeriv K X s) :=
    (force_periodic hg.2.1 (hX.1.2.1 _ hs).1).derivative
  obtain ⟨a,ha,ha'⟩ := bounded_family ht hX.1.continuous_A
    (fun s hs => (hX.1.2.1 _ hs).1.periodic_deriv)
  obtain ⟨b,hb₀,hb'⟩ := bounded_family ht hX.1.continuous_DV
    (fun s hs => (hX.1.2.1 _ hs).2.1.derivative)
  obtain ⟨c,hc,hc'⟩ := bounded_family ht hf.continuousOn hpf
  obtain ⟨d,hd₀,hd'⟩ := bounded_family ht hd (fun s hs => (hp s hs).1)
  obtain ⟨v,hv₀,hv'⟩ := bounded_family ht hv (fun s hs => (hp s hs).2.1)
  obtain ⟨w,hw,hw'⟩ := bounded_family ht hb.continuousOn (fun s hs => (hp s hs).2.2)
  obtain ⟨e,he,he'⟩ := bounded_family (Y := fun s => fderiv ℝ (B s)) ht
    (smooth_label_derivative hb).continuousOn (fun s hs => (hp s hs).2.2.derivative)
  obtain ⟨g,hg₀,hg'⟩ := bounded_family (Y := fun s => fderiv ℝ (accelDeriv K X s)) ht
    (smooth_label_derivative hf).continuousOn (fun s hs => (hpf s hs).derivative)
  let M := 1+a+b+c+d+v+w+e+g
  refine ⟨M,by unfold M; linarith,?_⟩
  intro s hs i l
  have hs' := Icc_subset_Ico_right ht hs
  have heM : e ≤ M := by unfold M; linarith
  have hgM : g ≤ M := by unfold M; linarith
  refine ⟨fun q => (model_norm _ _ _).trans ((add_le_add (ha' s hs q) (hd' s hs q)).trans ?_),
    fun q => (model_norm _ _ _).trans ((add_le_add (hb' s hs q) (hv' s hs q)).trans ?_),
    fun q => (model_norm _ _ _).trans ((add_le_add (hc' s hs q) (hw' s hs q)).trans ?_),
    fun q => (hw' s hs q).trans ?_,fun q => (he' s hs q).trans heM,?_,?_⟩
  · unfold M; linarith
  · unfold M; linarith
  · unfold M; linarith
  · unfold M; linarith
  · exact periodic_lip (hpf s hs')
      ((slice_smooth (f := fun t => F K (X.x t)) hX.1.smooth_force hs').fderiv_right
        (m := ∞) (by simp) |>.differentiable (by simp))
      (fun q => (hg' s hs q).trans hgM)
  · exact periodic_lip (hp s hs').2.2 ((slice_smooth hb hs').differentiable (by simp))
      (fun q => (he' s hs q).trans heM)

end ColdSheet.Three.Density.Track
