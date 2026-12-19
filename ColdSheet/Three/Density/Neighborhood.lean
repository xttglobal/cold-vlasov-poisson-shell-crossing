/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Open
import Mathlib.Topology.MetricSpace.Thickening

/-! # A uniform neighborhood on any earlier interval -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {K : Field} {Γ φ ψ : Potential} {X Y : Sheet} {T τ a η C s : ℝ}

lemma det_neighborhood (hx : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (ha : a < τ) :
    ∃ l ∈ Ioc (0:ℝ) 1, ∃ d : ℝ, 0 < d ∧
      ∀ t ∈ Icc 0 a, ∀ q, ∀ L : Mat, ‖L - A X t q‖ ≤ d → l ≤ L.det := by
  obtain ⟨c,hc,hJ⟩ := hi.1
  let l := min (c*(τ-a)/2) 1
  have hl : 0 < l := lt_min (half_pos (mul_pos hc (sub_pos.mpr ha))) zero_lt_one
  let B := Function.uncurry (A X) '' (Icc 0 a ×ˢ cube)
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_cube).image_of_continuousOn
    (hx.1.continuous_A.mono (prod_mono (Icc_subset_Ico_right ha) (subset_univ cube)))
  have hh : B ⊆ {L : Mat | l < L.det} := by
    rintro _ ⟨⟨t,q⟩,ht,rfl⟩
    have hj := hJ t (Icc_subset_Ico_right ha ht.1) q
    exact lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self (mul_pos hc (sub_pos.mpr ha))))
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.2 _) hc.le).trans hj)
  obtain ⟨d,hd,hsub⟩ := hB.exists_thickening_subset_open
    (isOpen_lt continuous_const ContinuousLinearMap.continuous_det) hh
  refine ⟨l,⟨hl,min_le_right _ _⟩,d/2,half_pos hd,?_⟩
  intro t ht q L hL
  have hp : Periodic3 (A X t) := lift_derivative (hx.1.2.1 t (Icc_subset_Ico_right ha ht)).1
  have hb : A X t q ∈ B := ⟨(t,rep (proj q)),⟨ht,rep_mem _⟩,hp _ _ (proj_rep _)⟩
  exact le_of_lt (hsub (Metric.mem_thickening_iff.mpr
    ⟨_,hb,by rw [dist_eq_norm]; exact hL.trans_lt (half_lt_self hd)⟩))

lemma eulerian_bound (hg : IsGreen Γ K) (hy : Classical K ψ Y (Ico 0 T))
    (hs : s ∈ Ico 0 T) {B c : ℝ} (hb : 0 ≤ B) (hc : 0 < c)
    (hA : ∀ p v, c * ‖v‖ ≤ ‖A Y s p v‖)
    (hF : ∀ p, ‖fderiv ℝ (F K (Y.x s)) p‖ ≤ B) (x : E) :
    ‖fderiv ℝ (convolution K (rho (Y.x s))) x‖ ≤ B/c := by
  have hL := (hy.1.2.1 s hs).1
  have hC := slice_smooth hy.1.2.2.1 hs
  have hP := hy.2 s hs
  have hI := hL.bijective hC hP
  obtain ⟨q,rfl⟩ := hI.2 x
  obtain ⟨L,hD⟩ := equiv_derivative hC hP q
  have hd := (convolution_hasFDeriv hg (hL.rho_periodic hI) (rho_smooth hC hP hI)
    (Y.x s q)).differentiableAt
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hb hc.le)
  intro w
  obtain ⟨v,rfl⟩ := L.surjective w
  have he : L v = A Y s q v := by rw [A,hD.fderiv]; rfl
  rw [he]
  have h := (fderiv ℝ (F K (Y.x s)) q).le_of_opNorm_le (hF q) v
  rw [force_convolution hg hL hC hP hI, fderiv_comp q hd (hC.differentiable (by simp) q)] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr ((show B * ‖v‖ * c = B * (c * ‖v‖) by ring).le.trans
    (mul_le_mul_of_nonneg_left (hA q v) hb))

lemma compact_force_estimate (hg : IsGreen Γ K) (hy : Classical K ψ Y (Ico 0 T))
    (hest : BesovEstimate K X τ η C) (hC : 0 ≤ C)
    (hs : s ∈ Ico 0 T) (hs' : s ∈ Icc 0 τ) {D l : ℝ} (hl : l ∈ Ioc (0:ℝ) 1)
    (hnear : ∀ p, ‖A Y s p - A X s p‖ ≤ η) (hdet : ∀ p, l ≤ J Y s p)
    (hD : 2 + seminorm (Y.x s) ≤ D) :
    (∀ j, modulus (F K (Y.x s)) (scale j) ≤ C/l*D * envelope (Y.x s) (scale j)) ∧
      ∀ p, ‖fderiv ℝ (F K (Y.x s)) p‖ ≤ C/l*D^2 := by
  have hL := (hy.1.2.1 s hs).1
  have hc := slice_smooth hy.1.2.2.1 hs
  obtain ⟨hm,hb⟩ := hest s hs' _ hL hc (hL.bijective hc (hy.2 s hs)) hnear _ hl hdet
  have hp := force_periodic hg.2.1 hL
  have hf := slice_smooth (f := fun t => F K (Y.x t)) hy.1.smooth_force hs
  obtain ⟨M,hM⟩ := hp.derivative.bounded (hf.continuous_fderiv (by simp))
  have hn := div_nonneg hC hl.1.le
  refine ⟨fun j => (hm j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hn)
    (envelope_nonneg _ j)),?_⟩
  intro p
  have hh : BddAbove (range (fun p => ‖fderiv ℝ (F K (Y.x s)) p‖)) :=
    ⟨M,forall_mem_range.mpr hM⟩
  exact (le_ciSup hh p).trans ((le_add_of_nonneg_left (seminorm_nonneg _)).trans
    (hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_two (seminorm_nonneg _)) hD _) hn)))

theorem compact_neighborhood (hg : IsGreen Γ K) (hx : Classical K φ X (Ico 0 τ))
    (hi : Inputs X τ) (ha : a < τ)
    (hη : 0 < η) (hC : 0 < C) (hest : BesovEstimate K X τ η C) :
    ∃ e ∈ Ioc (0:ℝ) 1, ∃ L M : ℝ, 0 < L ∧ 0 ≤ M ∧
    (∀ u ∈ Icc 0 a, ∀ x, rho (X.x u) x ≤ M ∧
      ‖fderiv ℝ (convolution K (rho (X.x u))) x‖ ≤ M) ∧
    ∀ {ψ : Potential} {Y : Sheet} {T u : ℝ}, Classical K ψ Y (Ico 0 T) → u ∈ Ico 0 T →
      u ∈ Icc 0 a → seminorm (Y.x u - X.x u) ≤ e →
      (∀ j, modulus (F K (Y.x u)) (scale j) ≤ L * envelope (Y.x u) (scale j)) ∧
      (∀ x, ‖fderiv ℝ (convolution K (rho (Y.x u))) x‖ ≤ M) := by
  obtain ⟨l,hl,d,hd,hdet⟩ := det_neighborhood hx hi ha
  obtain ⟨c,hc,hlow⟩ := compact_lower hx ha hx.1.continuous_A
  obtain ⟨B,hB,hbound⟩ := reference_seminorm hx hi
  obtain ⟨N,hN,hX⟩ := hx.spatial_bounds hg ha
  let e := min 1 (min η (min d (c/2)) / 3)
  have he : 0 < e := lt_min zero_lt_one (div_pos (lt_min hη (lt_min hd (half_pos hc))) (by norm_num))
  have he' : 3*e ≤ min η (min d (c/2)) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp (min_le_right _ _)
  let D := 2 + (B+e)
  have hD : 0 < D := add_pos zero_lt_two (add_pos hB he)
  let M := max N (C/l*D^2/(c/2))
  refine ⟨e,⟨he,min_le_left _ _⟩,C/l*D,M,mul_pos (div_pos hC hl.1) hD,
    hN.trans (le_max_left _ _),fun u hu x => ⟨(hX u hu x).1.trans (le_max_left _ _),
      (hX u hu x).2.trans (le_max_left _ _)⟩,?_⟩
  intro ψ Y T u hy hu hu' hsmall
  have huX := Icc_subset_Ico_right ha hu'
  have hyL := (hy.1.2.1 u hu).1
  have hxL := (hx.1.2.1 u huX).1
  have hcy := slice_smooth hy.1.2.2.1 hu
  have hcx := slice_smooth hx.1.2.2.1 huX
  have hd' (p) : ‖A Y u p - A X u p‖ ≤ min η (min d (c/2)) :=
    (derivative_displacement (displacement_periodic hyL hxL) hcy hcx p).trans
      ((mul_le_mul_of_nonneg_left hsmall (by norm_num)).trans he')
  have hm := compact_force_estimate hg hy hest hC.le hu (Ico_subset_Icc_self huX) hl
    (fun p => (le_min_iff.mp (hd' p)).1)
    (fun p => hdet u hu' p _ (le_min_iff.mp (le_min_iff.mp (hd' p)).2).1)
    (add_le_add (le_refl 2) ((seminorm_le_add hyL hxL hcy hcx).trans
      (add_le_add (hbound u huX).1 hsmall)))
  refine ⟨hm.1,fun x => (eulerian_bound hg hy hu (mul_nonneg (div_nonneg hC.le hl.1.le) (sq_nonneg D)) (half_pos hc) ?_ hm.2 x).trans
    (le_max_right _ _)⟩
  intro p v
  have hb := (A Y u p - A X u p).le_of_opNorm_le
    (le_min_iff.mp (le_min_iff.mp (hd' p)).2).2 v
  rw [sub_apply,norm_sub_rev] at hb
  linarith only [hlow u hu' p v,(norm_sub_norm_le _ _).trans hb]

end ColdSheet.Three.Density
