/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Motion
import ColdSheet.Three.Before.Spatial
import Mathlib.Analysis.Normed.Ring.Units

/-! # Joint force regularity and bounds on compact classical intervals -/
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {Γ φ : Potential} {K : Field} {X : Sheet} {T S : ℝ}

lemma Classical.motion (h : Classical K φ X (Ico 0 T)) : LocalMotion K X T :=
  ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2,h.2⟩

private lemma smooth_force_aux
    (hv : ContDiffOn ℝ ∞ (Function.uncurry X.v) (Ico 0 T ×ˢ univ))
    (hv' : ∀ t ∈ Ico 0 T, ∀ q, Absolute K (X.x t) q ∧
      HasDerivWithinAt (fun s => X.v s q) (F K (X.x t) q) (Ico 0 T) t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F K (X.x p.1) p.2) (Ico 0 T ×ˢ univ) := by
  have hd := hv.fderivWithin (m := ∞) ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
    (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1:ℝ),(0:E))))).congr ?_
  rintro ⟨t,q⟩ ht
  have he := (hv.differentiableOn (by simp) (t,q) ht).hasFDerivWithinAt
  have hi : HasDerivWithinAt (fun s => (s,q)) (1,(0:E)) (Ico 0 T) t :=
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q)).hasDerivWithinAt
  have hu := uniqueDiffOn_Ico 0 T t ht.1
  have hF := he.comp_hasDerivWithinAt (f := fun s => (s,q)) t hi (fun s hs => ⟨hs,mem_univ _⟩)
  exact ((hv' t ht.1 q).2.derivWithin hu).symm.trans (hF.derivWithin hu)

lemma SmoothSheet.smooth_force (h : SmoothSheet K φ X (Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F K (X.x p.1) p.2) (Ico 0 T ×ˢ univ) :=
  smooth_force_aux h.2.2.2.1 h.2.2.2.2

lemma LocalMotion.smooth_force (h : LocalMotion K X T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F K (X.x p.1) p.2) (Ico 0 T ×ˢ univ) :=
  smooth_force_aux h.2.2.1 h.2.2.2.1

lemma LocalMotion.continuous_A (h : LocalMotion K X T) :
    ContinuousOn (Function.uncurry (A X)) (Ico 0 T ×ˢ univ) :=
  continuousOn_label_derivative h.2.1

lemma LocalMotion.continuous_DF (h : LocalMotion K X T) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (F K (X.x p.1)) p.2) (Ico 0 T ×ˢ univ) :=
  continuousOn_label_derivative (f := fun t => F K (X.x t)) h.smooth_force

lemma SmoothSheet.continuous_DF (h : SmoothSheet K φ X (Ico 0 T)) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (F K (X.x p.1)) p.2) (Ico 0 T ×ˢ univ) :=
  continuousOn_label_derivative (f := fun t => F K (X.x t)) h.smooth_force

lemma LocalMotion.A_unit (h : LocalMotion K X T) {t : ℝ} (ht : t ∈ Ico 0 T)
    (q : E) : IsUnit (A X t q) := by
  obtain ⟨e,he⟩ := equiv_derivative (slice_smooth h.2.1 ht) (h.2.2.2.2 t ht) q
  exact ⟨e.toUnit,he.fderiv.symm⟩

lemma LocalMotion.continuous_H (hg : IsGreen Γ K) (h : LocalMotion K X T) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (convolution K (rho (X.x p.1))) (X.x p.1 p.2))
      (Ico 0 T ×ˢ univ) := by
  have hi : ContinuousOn (fun p : ℝ × E => Ring.inverse (A X p.1 p.2)) (Ico 0 T ×ˢ univ) := by
    intro p hp
    have hu := h.A_unit hp.1 p.2
    have hii : ContinuousAt Ring.inverse (A X p.1 p.2) := NormedRing.inverse_continuousAt hu.unit
    exact hii.comp_continuousWithinAt (f := Function.uncurry (A X))
      (h.continuous_A p hp)
  refine (h.continuous_DF.mul hi).congr ?_
  rintro ⟨t,q⟩ ht
  have hl := (h.1 t ht.1).1
  have hc := slice_smooth h.2.1 ht.1
  have hj := h.2.2.2.2 t ht.1
  have hb := hl.bijective hc hj
  have hd := (convolution_hasFDeriv hg (hl.rho_periodic hb) (rho_smooth hc hj hb)
    (X.x t q)).differentiableAt
  simp only [Pi.mul_apply]
  rw [force_convolution hg hl hc hj hb, fderiv_comp q hd (hc.differentiable (by simp) q)]
  let D := fderiv ℝ (convolution K (rho (X.x t))) (X.x t q)
  change D = D * A X t q * Ring.inverse (A X t q)
  rw [mul_assoc,Ring.mul_inverse_cancel _ (h.A_unit ht.1 q),mul_one]

lemma Lift.proj_eq {Y : Field} (hl : Lift Y) {p q : E} (h : proj p = proj q) :
    proj (Y p) = proj (Y q) := by
  have he := congrArg proj (hl p q h)
  dsimp only at he
  rw [proj_sub,proj_sub,h] at he
  exact sub_left_inj.mp he

/-- A common constant for the Eulerian density and force derivative on any
closed subinterval, including its initial face. -/
theorem LocalMotion.spatial_bounds (hg : IsGreen Γ K) (h : LocalMotion K X T)
    (hst : S < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, ∀ x,
      rho (X.x t) x ≤ M ∧ ‖fderiv ℝ (convolution K (rho (X.x t))) x‖ ≤ M := by
  have hsub : Icc 0 S ×ˢ cube ⊆ Ico 0 T ×ˢ (univ : Set E) :=
    prod_mono (Icc_subset_Ico_right hst) (subset_univ _)
  have hc : ContinuousOn (fun p : ℝ × E => (J X p.1 p.2)⁻¹) (Ico 0 T ×ˢ univ) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn h.continuous_A).inv₀
      (fun p hp => (h.2.2.2.2 p.1 hp.1 p.2).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn (hc.mono hsub)
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    ((h.continuous_H hg).mono hsub)
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro t ht x
  have ht' : t ∈ Ico 0 T := Icc_subset_Ico_right hst ht
  have hl := (h.1 t ht').1
  have hb := hl.bijective (slice_smooth h.2.1 ht') (h.2.2.2.2 t ht')
  obtain ⟨q,rfl⟩ := hb.2 x
  let p := rep (proj q)
  have hp : (t,p) ∈ Icc 0 S ×ˢ cube := ⟨ht,rep_mem _⟩
  have he : proj (X.x t q) = proj (X.x t p) := hl.proj_eq (proj_rep _).symm
  have hr := hl.rho_periodic hb
  rw [(convolution_periodic (K := K) hr).derivative _ _ he,hr _ _ he,rho_image hb]
  exact ⟨(le_abs_self _).trans ((hC (t,p) hp).trans
    ((le_max_left _ _).trans (le_max_right _ _))),
    (hD (t,p) hp).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma Classical.A_unit (h : Classical K φ X (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T)
    (q : E) : IsUnit (A X t q) := h.motion.A_unit ht q

lemma Classical.continuous_H (hg : IsGreen Γ K) (h : Classical K φ X (Ico 0 T)) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (convolution K (rho (X.x p.1))) (X.x p.1 p.2))
      (Ico 0 T ×ˢ univ) := h.motion.continuous_H hg

theorem Classical.spatial_bounds (hg : IsGreen Γ K) (h : Classical K φ X (Ico 0 T))
    (hst : S < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, ∀ x,
      rho (X.x t) x ≤ M ∧ ‖fderiv ℝ (convolution K (rho (X.x t))) x‖ ≤ M :=
  h.motion.spatial_bounds hg hst

end ColdSheet.Three
