/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Norm
import ColdSheet.Three.Before.Time

/-! # Uniform reference bounds up to the crossing -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma modulus_holder {B : ℝ} {g : Field} (hg : Differentiable ℝ g) (hb : 0 ≤ B)
    (hh : HolderBound (fderiv ℝ g) (1/2) B) (j : ℕ) :
    modulus g (scale j) ≤ B * (3/4)^j := by
  refine modulus_le g (scale_pos j) ?_
  intro q h hv
  let d : Field := fun p => g (p+h) - g p
  have hd (x : E) : HasFDerivAt d (fderiv ℝ g (x+h) - fderiv ℝ g x) x :=
    ((hasFDerivAt_comp_add_right h).mpr (hg _).hasFDerivAt).sub (hg x).hasFDerivAt
  have ht (x : E) : td (x+h) x ≤ scale j :=
    (td_le_norm_sub _ _).trans (by rwa [add_sub_cancel_left])
  have hs : √(scale j) ≤ (3/4)^j := by
    refine (sqrt_le_iff).mpr ⟨pow_nonneg (by norm_num) _, ?_⟩
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num) j
  have hc (x : E) : ‖fderiv ℝ d x‖ ≤ B * (3/4)^j := by
    rw [(hd x).fderiv]
    refine (hh _ _).trans (mul_le_mul_of_nonneg_left ?_ hb)
    rw [← sqrt_eq_rpow]
    exact (sqrt_le_sqrt (ht x)).trans hs
  have he : secondDiff g q h = d q - d (q-h) := by
    simp only [secondDiff, d, sub_add_cancel, two_smul]
    abel
  rw [he]
  have hle := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hd x).differentiableAt) (fun x _ => hc x) (mem_univ (q-h)) (mem_univ q)
  rw [sub_sub_cancel, mul_comm] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hv (mul_nonneg hb (pow_nonneg (by norm_num) _)))

lemma seminorm_holder {B : ℝ} {g : Field} (hg : Differentiable ℝ g) (hb : 0 ≤ B)
    (hh : HolderBound (fderiv ℝ g) (1/2) B) : seminorm g ≤ 4*B := by
  have hgeom := summable_geometric_of_lt_one (show (0:ℝ) ≤ 3 / 4 by norm_num)
    (by norm_num : (3:ℝ)/4 < 1)
  have hsum := Summable.of_nonneg_of_le (fun j => modulus_nonneg g (scale_pos j).le)
    (modulus_holder hg hb hh) (hgeom.mul_left B)
  refine (hsum.tsum_le_tsum (modulus_holder hg hb hh) (hgeom.mul_left B)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)]
  ring

theorem reference_seminorm {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}
    (hX : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ico 0 τ, seminorm (X.x t) ≤ D ∧ seminorm (X.v t) ≤ D := by
  obtain ⟨B,hB,hh⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  refine ⟨4*B,by positivity,?_⟩
  intro t ht
  exact ⟨seminorm_holder ((slice_smooth hX.1.2.2.1 ht).differentiable (by simp))
    hB.le (hh t (Ico_subset_Icc_self ht)).1,
    seminorm_holder ((slice_smooth hX.1.2.2.2.1 ht).differentiable (by simp))
      hB.le (hh t (Ico_subset_Icc_self ht)).2⟩

lemma rank_compact {ε : ℝ} (M : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : Mat, ‖L‖ ≤ M → ε ≤ L.det → c ≤ σ₂ L := by
  let B := Metric.closedBall (0 : Mat) M ∩ {L : Mat | ε ≤ L.det}
  have hB : IsCompact B := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ContinuousLinearMap.continuous_det)
  have hc : Continuous σ₂ := by
    refine Metric.continuous_iff.mpr fun x δ hδ => ⟨δ,hδ,fun y hy => ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs]
    rw [dist_eq_norm] at hy
    exact (sigma_lipschitz _ _).trans_lt hy
  have hp (L : Mat) (h : L ∈ B) : 0 < σ₂ L :=
    L.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
      (injective_of_det L (he.trans_le h.2)) 1 (by simp [E])
  obtain ⟨c,hc',hbound⟩ := hB.exists_forall_le' hc.continuousOn hp
  exact ⟨c,hc',fun L hl hd => hbound L ⟨by simpa [Metric.mem_closedBall] using hl,hd⟩⟩

theorem reference_margin {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}
    (hφ : InG K φ) (hX : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 τ, ∀ q, c ≤ σ₂ (A X t q) := by
  obtain ⟨D,_,hb⟩ := reference_seminorm hX hi
  obtain ⟨c,ε,hc,he,hr⟩ := hφ.2
  obtain ⟨c',hc',hr'⟩ := rank_compact (3*D+‖ContinuousLinearMap.id ℝ E‖) he
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro t ht q
  rcases le_total (J X t q) ε with hj | hj
  · exact (min_le_left _ _).trans (hr _ _ hX t ht q hj)
  · refine (min_le_right _ _).trans (hr' _ ?_ hj)
    have hp : Periodic3 (X.x t - id) := fun x y heq => (hX.1.2.1 t ht).1 x y heq
    have hd := derivative_displacement hp (slice_smooth hX.1.2.2.1 ht) contDiff_id q
    have hn : seminorm (X.x t - id) = seminorm (X.x t) :=
      tsum_congr fun _ => modulus_id_sub _ _
    rw [hn, fderiv_id] at hd
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (hd.trans (mul_le_mul_of_nonneg_left (hb t ht).1 (by norm_num))) le_rfl)

end ColdSheet.Three.Density
