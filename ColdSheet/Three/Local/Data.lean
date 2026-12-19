/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Euler
import ColdSheet.Three.Before.Time

/-! Uniform Eulerian data on a uniformly regular classical interval. -/
noncomputable section
open Set ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Local

variable {Γ K} {φ : Potential} {X : Sheet} {T : ℝ}

theorem euler_data (hg : IsGreen Γ K) (hX : Classical K φ X (Ico 0 T)) (hu : UniformRegular X T) :
    ∃ α M j : ℝ, α ∈ Ioo (0:ℝ) 1 ∧ 0 < M ∧ 0 < j ∧ ∀ t ∈ Ico 0 T,
      (∀ q, j ≤ jac (X.x t) q) ∧ ∃ v w : Jet α, ‖v‖ ≤ M ∧ ‖w‖ ≤ M ∧
      ContDiff ℝ ∞ (val v) ∧ ContDiff ℝ ∞ (val w) ∧
      val v ∘ X.x t = X.v t ∧ val w ∘ X.x t = F K (X.x t) := by
  obtain ⟨M,α,j,hM,ha,hj,hb⟩ := hu
  obtain ⟨C,hC,hc⟩ := det_quadratic
  obtain ⟨D,hD,hd⟩ := min_quadratic
  obtain ⟨L,hL⟩ := conv_operator hg ha (ContinuousLinearMap.id ℝ E)
  let B := D*M^2/j
  let V := M + M*B + (M+M*B*M)*B^α*B
  let H := C*M^2/j^2 * (D*M^2/j)^α * M
  let R := j⁻¹+H
  have hH : 0 < H := by unfold H; positivity
  have hR : 0 < R := by unfold R; positivity
  have hV : 0 < V := by unfold V B; positivity
  refine ⟨α,V + ‖L‖*R,j,ha,by positivity,hj,?_⟩
  intro t ht
  obtain ⟨hx,hv,h⟩ := hb t ht
  have hc' := slice_smooth hX.1.2.2.1 ht
  have hcv := slice_smooth hX.1.2.2.2.1 ht
  have hy := (hX.1.2.1 t ht).1
  have hper := (hX.1.2.1 t ht).2.1
  have hm (p) : ‖fderiv ℝ (X.x t) p‖ ≤ M := (h p).2.2.1
  have hp (p) : j ≤ jac (X.x t) p := (h p).2.2.2.2
  have hj' (p) := hj.trans_le (hp p)
  have hbij := hy.bijective hc' hj'
  obtain ⟨v,hev,hv'⟩ := velocity_jet ha hM hj hD hy hc' hm hp hx (hd M hM)
    hper hcv (fun p => (h p).2.1) (fun p => (h p).2.2.2.1) hv
  have hr := hy.rho_periodic hbij
  have hrs := rho_smooth hc' hj' hbij
  have hrh : HolderBound (rho (X.x t)) α H :=
    rho_holder hy hc' hbij hC hD hM hj hM.le ha.1.le hm hp (hd M hM) (hc M hM) hx
  have hrb (q) : ‖rho (X.x t) q‖ ≤ R := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hj' _).le)]
    exact (inv_anti₀ hj (hp _)).trans (le_add_of_nonneg_right hH.le)
  obtain ⟨a,hea,hna⟩ := scalar_mem hR.le hr hrs.continuous hrb (α := α)
    (fun p q => (hrh p q).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (inv_pos.mpr hj).le) (Real.rpow_nonneg (td_nonneg _ _) _)))
  have hew : val (L a) = convolution K (rho (X.x t)) := by rw [hL,hea]; rfl
  refine ⟨hp,v,L a,hv'.trans (le_add_of_nonneg_right (by positivity)),
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hna (norm_nonneg _))).trans
      (le_add_of_nonneg_left hV.le),?_,?_,?_,?_⟩
  · rw [hev]
    exact hcv.comp (smooth_inverse hc' hj' hbij)
  · rw [hew]
    exact conv_smooth hg hr hrs
  · rw [hev]
    exact funext fun p => congrArg (X.v t) (Function.leftInverse_invFun hbij.1 p)
  · rw [hew,force_convolution hg hy hc' hj' hbij]

end ColdSheet.Three.Local
