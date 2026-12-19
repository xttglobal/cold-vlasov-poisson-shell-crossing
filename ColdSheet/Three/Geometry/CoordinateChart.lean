/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.ContactLimit
import ColdSheet.Three.Geometry.Erase

/-! # A transverse coordinate plane on each label chart

If deleting any coordinate leaves a kernel direction, every matrix
unit is annihilated by the derivative of the determinant. Thus one of
the three coordinate planes is transverse, including at a singular point.
-/
noncomputable section
open Set Metric InnerProductSpace NormedSpace
open scoped InnerProductSpace
namespace ColdSheet.Three.Geometry

lemma coordinate_injective {L : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0) :
    ∃ i : Fin 3, ∀ v : E, v i = 0 → L v = 0 → v = 0 := by
  by_contra! h
  obtain ⟨v,_,hv,hv'⟩ := h 0
  have he : jac L = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v,hv,hv'⟩)
  have hh (i j : Fin 3) : fderiv ℝ jac L (atom i j) = 0 := by
    obtain ⟨u,hu,hL,hu'⟩ := h j
    apply jac_kernel L _ hu' hL
    have hrep : ⟪axes j,u⟫_ℝ = u j := (axes.repr_apply_apply u j).symm
    rw [atom,rankOne_apply,hrep,hu,zero_smul]
  apply hj he
  apply ContinuousLinearMap.ext
  intro D
  conv_lhs => rw [decompose D]
  simp only [map_sum,map_smul,hh,smul_zero,Finset.sum_const_zero,zero_apply]

lemma coordinate_lower {L : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0) :
    ∃ (i : Fin 3) (c : ℝ), 0 < c ∧ ∀ v : E, v i = 0 → c*‖v‖ ≤ ‖L v‖ := by
  obtain ⟨i,hi⟩ := coordinate_injective hj
  let S := sphere (0:E) 1 ∩ {v : E | v i = 0}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous continuous_const)
  have hp (v) (hv : v ∈ S) : 0 < ‖L v‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have hn := hv.1
    rw [mem_sphere,dist_zero_right,hi v hv.2 h,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨c,hc,h⟩ := hS.exists_forall_le' L.continuous.norm.continuousOn hp
  refine ⟨i,c,hc,?_⟩
  intro v hv
  by_cases he : v = 0
  · simp [he]
  have hm : NormedSpace.normalize v ∈ S := by
    refine ⟨by rwa [mem_sphere,dist_zero_right,norm_normalize_eq_one_iff],?_⟩
    change ‖v‖⁻¹ * v i = 0
    rw [hv,mul_zero]
  have hh := h _ hm
  have hp := norm_pos_iff.mpr he
  rw [NormedSpace.normalize,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    le_inv_mul_iff₀ hp] at hh
  rwa [mul_comm]

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem coordinate_chart (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (p : E) : ∃ (i : Fin 3) (c r δ : ℝ), 0 < c ∧ 0 < r ∧ 0 < δ ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.C₀*w.h ≤ δ → MapClass X Y w t →
      ∀ s ∈ w.interval t, ∀ a b : E, ‖a-p‖ ≤ r → ‖b-p‖ ≤ r → a i = b i →
        c*‖a-b‖ ≤ td (Y.x s a) (Y.x s b) := by
  obtain ⟨i,c,hc₀,hl⟩ := coordinate_lower (endpoint_rank hτ hc hi p)
  obtain ⟨ρ,hρ,hu⟩ := uniform_cont_A hτ hi (by positivity : 0 < c/4)
  let L := A X τ p
  let M := ‖L‖ + c
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) hc₀
  let r := min ρ ((1/4)/M)
  refine ⟨i,c/2,r,c/4,by positivity,by unfold r; positivity,by positivity,?_⟩
  intro w Y t hw hsm hy s hs a b ha hb he
  have hbound (x) (hx : ‖x-p‖ ≤ r) : ‖A Y s x - L‖ ≤ c/2 := by
    have ha' : ‖A Y s x - A X τ x‖ ≤ c/4 := (le_add_of_nonneg_left
      (norm_nonneg _)).trans ((class_close hτ hc hi hw hy hs x).trans hsm)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A X τ x) _).trans
      ((add_le_add ha' (hu x p (hx.trans (min_le_left _ _)))).trans_eq (by ring))
  have h := gap_space (q := b) hy hs ha hb hbound
  simp only [gap,sub_self,sub_zero] at h
  have hn : ‖a-b‖ ≤ 2*r := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ p _).trans (add_le_add ha
      ((norm_sub_rev _ _).le.trans hb))
  have hnear : ‖Y.x s a-Y.x s b‖ ≤ 1/2 := by
    have hr := (le_div_iff₀ hM).mp (show r ≤ (1/4)/M from min_le_right _ _)
    have hsize := norm_le_norm_sub_add (Y.x s a-Y.x s b) (L (a-b))
    have hM' := mul_le_mul_of_nonneg_left hn hM.le
    unfold M at hr hM'
    linarith only [hsize,h,L.le_opNorm (a-b),hM',hr,mul_nonneg hc₀.le (norm_nonneg (a-b))]
  rw [td_norm_sub _ _ hnear]
  have hl' : c*‖a-b‖ ≤ ‖L (a-b)‖ := hl _ (by change a i - b i = 0; rw [he,sub_self])
  have hrev := norm_sub_norm_le (L (a-b)) (Y.x s a-Y.x s b)
  rw [norm_sub_rev (L (a-b))] at hrev
  linarith only [hl',h,hrev]

end ColdSheet.Three.Geometry
