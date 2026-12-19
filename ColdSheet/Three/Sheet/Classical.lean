/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.EarlyAgreement
import ColdSheet.Three.Sheet.WindowData
import ColdSheet.Three.Before.Time

/-! # Identification of a regular limit before crossing
Once a limit solves the sheet equation, its classical identification uses
only the initial data, independently of how it was approximated. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
open ColdSheet.Three.Geometry
namespace ColdSheet.Three.Sheet
variable {K : Field} {Γ φ : Potential} {R X : Sheet} {T t τ : ℝ}

lemma smooth_periodic_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → E → G} (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 τ ×ˢ univ))
    (hp : ∀ s ∈ Ico 0 τ, Periodic3 (f s)) (ht : t < τ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t, ∀ p q,
      ‖f s p - f r q‖ ≤ L * (|s-r| + td p q) := by
  let D := closedBall (0:E) (Real.sqrt 3 + 1)
  have hsub : Icc 0 t ⊆ Ico 0 τ := Icc_subset_Ico_right ht
  obtain ⟨L,hL⟩ := (hf.mono (prod_mono hsub (subset_univ D))).exists_lipschitzOnWith
    (by simp) ((convex_Icc _ _).prod (convex_closedBall _ _))
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨L,L.coe_nonneg,fun s hs r hr p q => ?_⟩
  let y := rep (proj q)
  obtain ⟨x,hx,hd⟩ := nearest p y
  have hy : proj y = proj q := proj_rep _
  have he : td p y = td p q := by rw [td,td,hy]
  rw [he] at hd
  have hy' : y ∈ D := by
    rw [mem_closedBall,dist_zero_right]
    exact (rep_bound _).trans (le_add_of_nonneg_right zero_le_one)
  have hx' : x ∈ D := by
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_norm_sub_add x y).trans (by
      rw [add_comm,hd]
      exact add_le_add (rep_bound _) (td_le_one _ _))
  have h := hL.dist_le_mul (s,x) ⟨hs,hx'⟩ (r,y) ⟨hr,hy'⟩
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq,dist_eq_norm,hd] at h
  rw [← hp s (hsub hs) _ _ hx,← hp r (hsub hr) _ _ hy]
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (td_nonneg _ _)) (le_add_of_nonneg_left (abs_nonneg _)))
    L.coe_nonneg)

lemma smooth_label {f : ℝ → Field}
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 τ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => fderiv ℝ (f z.1) z.2) (Ico 0 τ ×ˢ univ) := by
  have hd := h.fderivWithin (m := ∞) ((uniqueDiffOn_Ico 0 τ).prod uniqueDiffOn_univ)
    (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_
  rintro ⟨t,q⟩ hz
  have h₁ := (h.differentiableOn (by simp) (t,q) hz).hasFDerivWithinAt
  exact (h₁.comp_hasFDerivAt q (hasFDerivAt_prodMk_right t q)
    (Eventually.of_forall (fun _ => ⟨hz.1,mem_univ _⟩))).fderiv

lemma smooth_A (h : SmoothSheet K φ R (Ico 0 τ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (A R)) (Ico 0 τ ×ˢ univ) :=
  smooth_label h.2.2.1

theorem regular_before (h : SmoothSheet K φ R (Ico 0 τ)) (ht : t < τ) :
    RegularSheet K φ R t := by
  have hsub : Icc 0 t ⊆ Ico 0 τ := Icc_subset_Ico_right ht
  obtain ⟨M,hM,hm⟩ := smooth_periodic_bound (smooth_A h)
    (fun s hs => lift_deriv (h.2.1 s hs).1) ht
  have hv := smooth_periodic_bound h.2.2.2.1 (fun s hs => (h.2.1 s hs).2.1) ht
  refine ⟨h.1,⟨?_, fun s hs => (slice_smooth h.2.2.1 (hsub hs)).differentiable (by simp),
    h.continuous_A.mono (prod_mono_left hsub),hv⟩,⟨1,M,one_pos,hM,?_⟩,?_⟩
  · intro s hs
    obtain ⟨hl,hp,hd⟩ := h.2.1 s (hsub hs)
    exact ⟨hl,hp,fun q => (hd q).mono hsub⟩
  · intro s hs p q
    simpa only [Real.rpow_one,sub_self,abs_zero,zero_add] using hm s hs s hs p q
  intro q
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hh := h.2.2.2.2 s (hsub (Ioo_subset_Icc_self hs)) q
  exact ⟨hh.1,hh.2.hasDerivAt (Ico_mem_nhds hs.1 (hs.2.trans ht))⟩

theorem regular_shrink (h : RegularSheet K φ X T) (ht : t ≤ T) :
    RegularSheet K φ X t := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  obtain ⟨hi,hr,⟨β,B,hβ,hB,hb⟩,he⟩ := h
  exact ⟨hi,regularity_mono hr hsub,⟨β,B,hβ,hB,fun s hs => hb s (hsub hs)⟩,
    fun q => ae_restrict_of_ae_restrict_of_subset hsub (he q)⟩

theorem classical_of_regular (hg : IsGreen Γ K) (_hτ : 0 < τ)
    (hc : Classical K φ R (Ico 0 τ)) (hX : RegularSheet K φ X T) (hT : τ ≤ T) :
    Classical K φ X (Ico 0 τ) := by
  have he (s : ℝ) (hs : s ∈ Ico 0 τ) : X.x s = R.x s ∧ X.v s = R.v s := by
    have hx := regular_shrink hX (hs.2.le.trans hT)
    have hu := right_mem_Icc.mpr hs.1
    exact before_agreement hg hc (regular_before hc.1 hs.2) hx le_rfl hu hs.2.le s hu
  have hsub : Ico 0 τ ⊆ Icc 0 T := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hT)
  refine ⟨⟨hX.1,(regularity_mono hX.2.1 hsub).1,
    hc.1.2.2.1.congr (fun z hz => congrFun (he z.1 hz.1).1 z.2),
    hc.1.2.2.2.1.congr (fun z hz => congrFun (he z.1 hz.1).2 z.2),?_⟩,?_⟩
  · intro s hs q
    rw [(he s hs).1]
    obtain ⟨hi,hd⟩ := hc.1.2.2.2.2 s hs q
    exact ⟨hi,hd.congr_of_mem (fun z hz => congrFun (he z hz).2 q) hs⟩
  · intro s hs q
    rw [J,A,(he s hs).1]
    exact hc.2 s hs q

end ColdSheet.Three.Sheet
