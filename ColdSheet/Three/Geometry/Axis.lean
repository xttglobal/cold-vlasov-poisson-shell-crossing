/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Normal

/-! # A scalar coordinate completing the space-time derivative

The cofactor applied to the velocity chord gives a canonical linear
coordinate in label space. Its continuity avoids any singular frame.
-/
noncomputable section
open Metric Set InnerProductSpace NormedSpace
open scoped InnerProductSpace
namespace ColdSheet.Three.Geometry

def axis (L : Mat) (W : E) : E →L[ℝ] ℝ :=
  (fderiv ℝ jac L).comp (rankOne ℝ W)

lemma continuous_axis : Continuous fun z : Mat × E => axis z.1 z.2 := by
  exact ((jac_smooth.continuous_fderiv (by simp)).comp continuous_fst).clm_comp
    ((rankOne ℝ).continuous.comp continuous_snd)

lemma unit_normal {L : Mat} (h : jac L = 0) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ u, ⟪n,L u⟫_ℝ = 0 := by
  have hne := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h
  have hn : (LinearMap.range L.toLinearMap)ᗮ ≠ ⊥ :=
    fun e => hne (LinearMap.ker_eq_bot_iff_range_eq_top.mpr
      (Submodule.orthogonal_eq_bot_iff.mp e))
  obtain ⟨n,hn',hn0⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨NormedSpace.normalize n,norm_normalize hn0,fun u => ?_⟩
  rw [NormedSpace.normalize, real_inner_smul_left,
    (Submodule.mem_orthogonal' _ _).mp hn' (L u) ⟨u,rfl⟩,mul_zero]

lemma axis_ne_zero {L V : Mat} {W n u : E} (hn : ‖n‖ = 1)
    (hL : ∀ x, ⟪n,L x⟫_ℝ = 0) (hW : ⟪n,W⟫_ℝ ≠ 0) (hV : fderiv ℝ jac L V ≠ 0)
    (hu : u ≠ 0) (hLu : L u = 0) :
    axis L W u ≠ 0 := by
  have hv := norm_normalize hu
  have hLv : L (NormedSpace.normalize u) = 0 := by rw [NormedSpace.normalize,map_smul,hLu,smul_zero]
  have hdet : fderiv ℝ jac L (rankOne ℝ n (NormedSpace.normalize u)) ≠ 0 := by
    intro he
    apply hV
    rw [jac_normal_component _ _ hv hn hLv hL,he,mul_zero]
  have hh : axis L W (NormedSpace.normalize u) ≠ 0 := by
    change fderiv ℝ jac L (rankOne ℝ W (NormedSpace.normalize u)) ≠ 0
    rw [jac_normal_component _ _ hv hn hLv hL,rankOne_apply,
      real_inner_self_eq_norm_sq,hv,one_pow,one_smul]
    exact mul_ne_zero hW hdet
  intro he
  exact hh (by rw [NormedSpace.normalize,map_smul,he,smul_zero])

lemma axis_inj {L V : Mat} {W n u : E} {a : ℝ} (hn : ‖n‖ = 1)
    (hL : ∀ x, ⟪n,L x⟫_ℝ = 0) (hW : ⟪n,W⟫_ℝ ≠ 0) (hV : fderiv ℝ jac L V ≠ 0)
    (he : L u + a • W = 0) (ha : axis L W u = 0) : u = 0 ∧ a = 0 := by
  have h := congrArg (fun x => ⟪n,x⟫_ℝ) he
  simp only [inner_add_right,hL,zero_add,real_inner_smul_right,inner_zero_right] at h
  have h0 := (mul_eq_zero.mp h).resolve_right hW
  rw [h0,zero_smul,add_zero] at he
  exact ⟨by_contra fun hu => axis_ne_zero hn hL hW hV hu he ha,h0⟩

end ColdSheet.Three.Geometry
