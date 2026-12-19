/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Near

/-! A uniform time on a bounded set of force parameters. Only the
displacement lies in the small ball. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Local

variable {α r M : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev End (α : ℝ) := Jet α →L[ℝ] Jet α

theorem local_bounds {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {f : V → H}
    (hr : 0 < r) (hs : ContDiffOn ℝ ∞ f (ball 0 r)) :
    ∃ s A : ℝ, 0 < s ∧ 0 < A ∧ closedBall (0:V) s ⊆ ball 0 r ∧
      ∀ x ∈ closedBall (0:V) s, ‖f x‖ ≤ A ∧ ‖fderiv ℝ f x‖ ≤ A := by
  have hs' := (hs _ (mem_ball_self hr)).contDiffAt (ball_mem_nhds _ hr)
  have h := hs'.continuousAt.norm
  have h' := (hs'.continuousAt_fderiv (by simp)).norm
  let B := ‖f 0‖ + ‖fderiv ℝ f 0‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hb : ∀ᶠ x in 𝓝 (0:V), x ∈ ball (0:V) r ∧ ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B := by
    have ha : ‖f 0‖ < B := by unfold B; linarith [norm_nonneg (fderiv ℝ f 0)]
    have hc : ‖fderiv ℝ f 0‖ < B := by unfold B; linarith [norm_nonneg (f 0)]
    filter_upwards [ball_mem_nhds _ hr,h.eventually (gt_mem_nhds ha),
      h'.eventually (gt_mem_nhds hc)] with x hx hy hz using ⟨hx,hy.le,hz.le⟩
  obtain ⟨s,hs₀,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  exact ⟨s,B,hs₀,hB,fun _ hx => (hball hx).1,fun _ hx => (hball hx).2⟩

def affine (A : V → V) (P : V → (V →L[ℝ] V)) (w x : V) := A x + P x w

theorem parameter_time [CompleteSpace V] {A : V → V} {P : V → (V →L[ℝ] V)}
    (hr : 0 < r) (hM : 0 < M) (ha : ContDiffOn ℝ ∞ A (ball 0 r))
    (hp : ContDiffOn ℝ ∞ P (ball 0 r)) :
    ∃ T : ℝ, 0 < T ∧ ∀ v w : V, ‖v‖ ≤ M → ‖w‖ ≤ M →
      ∃ u : ℝ → V × V, u 0 = (0,v) ∧ Soft.Solves (rhs (affine A P w)) T u ∧
        ∀ t ∈ Icc 0 T, (u t).1 ∈ ball (0:V) r := by
  let f := fun x => (A x,P x)
  have hf : ContDiffOn ℝ ∞ f (ball 0 r) := ha.prodMk hp
  obtain ⟨s,B,hs,hB,hsub,hb⟩ := local_bounds hr hf
  let C := (1+M)*B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨s/(M+s+C),by positivity,fun v w hv hw => ?_⟩
  let T : (V × (V →L[ℝ] V)) →L[ℝ] V := ContinuousLinearMap.fst ℝ _ _ +
    (ContinuousLinearMap.apply ℝ (V) w).comp (ContinuousLinearMap.snd ℝ _ _)
  have ht : ‖T‖ ≤ 1+M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [add_mul,one_mul]
    exact (norm_add_le z.1 (z.2 w)).trans (add_le_add (le_max_left _ _)
      ((z.2.le_opNorm _).trans (by rw [mul_comm]; exact mul_le_mul hw (le_max_right _ _) (norm_nonneg _) hM.le)))
  have hd (y) (hy : y ∈ closedBall (0:V) s) :
      HasFDerivAt (affine A P w) (T.comp (fderiv ℝ f y)) y :=
    T.hasFDerivAt.comp y (((hf _ (hsub hy)).contDiffAt
      (isOpen_ball.mem_nhds (hsub hy))).differentiableAt (by simp)).hasFDerivAt
  have hc (y) (hy : y ∈ closedBall (0:V) s) :
      ‖affine A P w y‖ ≤ C ∧ ‖fderiv ℝ (affine A P w) y‖ ≤ C := by
    rw [(hd y hy).fderiv]
    exact ⟨(T.le_opNorm _).trans (mul_le_mul ht (hb _ hy).1 (norm_nonneg _) (by positivity)),
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ht (hb _ hy).2 (norm_nonneg _) (by positivity))⟩
  obtain ⟨u,h0,hu,hU⟩ := newton_ball hM hs hC hv (fun y hy => (hd y hy).differentiableAt) hc
  exact ⟨u,h0,hu,fun _ ht => hsub (mem_closedBall_iff_norm.mpr
    ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp (hU ht))))⟩

end ColdSheet.Three.Local
