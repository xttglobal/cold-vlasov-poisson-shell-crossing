/-
Copyright (c) 2026 Winston Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin

The proof of picard_ball adapts Mathlib/Analysis/ODE/ExistUnique.lean,
exists_eq_forall_mem_Icc_hasDerivWithinAt, retaining the invariant ball.
-/
import ColdSheet.Three.Soft.Flow

/-! Uniform short-time existence for Newton's equation on a ball. -/
noncomputable section
open Set Metric ODE ColdSheet.Three.Soft
open scoped ContDiff NNReal
namespace ColdSheet.Three.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem picard_ball {f : H → H} {r B K : ℝ} (hr : 0 < r) (hB : 0 < B) (hK : 0 ≤ K)
    {x : H} (hl : ∀ z ∈ closedBall x r, ∀ w ∈ closedBall x r,
      ‖f z - f w‖ ≤ K * ‖z-w‖) (hb : ∀ z ∈ closedBall x r, ‖f z‖ ≤ B) :
    ∃ u, u 0 = x ∧ Solves f (r / B) u ∧ MapsTo u (Icc 0 (r / B)) (closedBall x r) := by
  let t₀ : Icc (0:ℝ) (r / B) := ⟨0,left_mem_Icc.mpr (div_pos hr hB).le⟩
  have hf : IsPicardLindelof (fun _ => f) t₀ x ⟨r,hr.le⟩ 0 ⟨B,hB.le⟩ ⟨K,hK⟩ := by
    refine ⟨fun _ _ => LipschitzOnWith.of_dist_le_mul ?_,fun _ _ => continuousOn_const,
      fun _ _ => hb,?_⟩
    · intro z hz w hw
      rw [dist_eq_norm,dist_eq_norm]
      exact hl z hz w hw
    · change B * max (r/B - 0) (0-0) ≤ r - (↑(0:ℝ≥0):ℝ)
      simp only [sub_zero,NNReal.coe_zero,max_eq_left (div_pos hr hB).le]
      rw [mul_div_cancel₀ _ hB.ne']
  have hx : x ∈ closedBall x (↑(0:ℝ≥0):ℝ) := mem_closedBall_self le_rfl
  obtain ⟨u,hu⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨u.compProj,?_,fun t ht => ?_,fun _ _ => u.compProj_mem_closedBall hf.mul_max_le⟩
  · change u.compProj t₀ = x
    rw [FunSpace.compProj_val, ← hu, FunSpace.next_apply₀]
  · apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      u.continuous_compProj.continuousOn (fun _ _ => u.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hu]
    rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

def rhs (L : H → H) (z : H × H) : H × H := (z.2,L z.1)

theorem newton_ball {L : H → H} {v x : H} {M r B : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hB : 0 < B) (hv : ‖v‖ ≤ M)
    (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℝ L y)
    (hb : ∀ y ∈ closedBall x r, ‖L y‖ ≤ B ∧ ‖fderiv ℝ L y‖ ≤ B) :
    ∃ u, u 0 = (x,v) ∧ Solves (rhs L) (r / (M+r+B)) u ∧
      MapsTo u (Icc 0 (r / (M+r+B))) (closedBall (x,v) r) := by
  apply picard_ball hr (by positivity) (show 0 ≤ 1 + B by positivity)
  · intro z hz w hw
    rw [rhs,rhs,Prod.norm_def]
    have h₁ : z.1 ∈ closedBall x r :=
      mem_closedBall_iff_norm.mpr ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hz))
    have h₂ : w.1 ∈ closedBall x r :=
      mem_closedBall_iff_norm.mpr ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hw))
    have h := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd
      (fun y hy => (hb y hy).2) h₂ h₁
    refine max_le ((show ‖z.2-w.2‖ ≤ ‖z-w‖ from le_max_right _ _).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hB.le))) (h.trans ?_)
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_max_left _ _)
      (norm_nonneg _) (by positivity)
  · intro z hz
    have hd : ‖z.2-v‖ ≤ r := (le_max_right _ _).trans (mem_closedBall_iff_norm.mp hz)
    have h₁ : z.1 ∈ closedBall x r :=
      mem_closedBall_iff_norm.mpr ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp hz))
    rw [rhs,Prod.norm_def]
    refine max_le ?_ ((hb z.1 h₁).1.trans (le_add_of_nonneg_left (by positivity)))
    calc
      ‖z.2‖ ≤ ‖v‖ + ‖z.2-v‖ := by simpa using norm_add_le v (z.2-v)
      _ ≤ M+r := add_le_add hv hd
      _ ≤ _ := le_add_of_nonneg_right hB.le

end ColdSheet.Three.Local
