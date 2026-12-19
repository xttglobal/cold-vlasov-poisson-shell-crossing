/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Construction
import ColdSheet.Three.Kernel.Calculus

/-! Only a neighborhood of the identity is needed to launch the sheet.
The smooth Banach extension need agree with the physical force solely at
smooth labels. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Local

variable {α r T : ℝ} {K : Field} {L : Jet α → Jet α}

theorem short_path (hr : 0 < r) (hs : ContDiffOn ℝ ∞ L (ball 0 r)) (v : Jet α) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → State α, u 0 = (0,v) ∧ Soft.Solves (rhs L) T u ∧
      ∀ t ∈ Icc 0 T, (u t).1 ∈ ball (0:Jet α) r := by
  have hs' := (hs _ (mem_ball_self hr)).contDiffAt (ball_mem_nhds _ hr)
  have h := hs'.continuousAt.norm
  have h' := (hs'.continuousAt_fderiv (by simp)).norm
  let B := ‖L 0‖ + ‖fderiv ℝ L 0‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have hb : ∀ᶠ x in 𝓝 (0:Jet α), x ∈ ball (0:Jet α) r ∧ ‖L x‖ ≤ B ∧ ‖fderiv ℝ L x‖ ≤ B := by
    have ha : ‖L 0‖ < B := by unfold B; linarith [norm_nonneg (fderiv ℝ L 0)]
    have hc : ‖fderiv ℝ L 0‖ < B := by unfold B; linarith [norm_nonneg (L 0)]
    filter_upwards [ball_mem_nhds _ hr,h.eventually (gt_mem_nhds ha),
      h'.eventually (gt_mem_nhds hc)] with x hx hy hz using ⟨hx,hy.le,hz.le⟩
  obtain ⟨s,hs₀,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  have hd (y : Jet α) (hy : y ∈ closedBall 0 s) : DifferentiableAt ℝ L y :=
    ((hs y (hball hy).1).contDiffAt (isOpen_ball.mem_nhds (hball hy).1)).differentiableAt (by simp)
  obtain ⟨u,h0,hu,hU⟩ := newton_ball (show 0 < ‖v‖+1 by positivity) hs₀ hB
    (le_add_of_nonneg_right zero_le_one) hd (fun _ hy => (hball hy).2)
  refine ⟨_,by positivity,u,h0,hu,fun t ht => (hball ?_).1⟩
  exact mem_closedBall_iff_norm.mpr ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp (hU ht)))

theorem near_smooth (ha : α ∈ Ioo (0:ℝ) 1)
    (hs : ContDiffOn ℝ ∞ L (ball 0 r))
    (he : ∀ x ∈ ball (0:Jet α) r, ∀ a, translate a (L x) = L (translate a x))
    {u : ℝ → State α} (hu : Soft.Solves (rhs L) T u)
    (hm : ∀ t ∈ Icc 0 T, (u t).1 ∈ ball (0:Jet α) r)
    (hx : ContDiff ℝ ∞ (val (u 0).1)) (hv : ContDiff ℝ ∞ (val (u 0).2)) :
    ContDiffOn ℝ ∞ (Function.uncurry (sheet u).x) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (sheet u).v) (Icc 0 T ×ˢ univ) := by
  let S : Set (State α) := Prod.fst ⁻¹' ball 0 r
  have ho : IsOpen S := isOpen_ball.preimage continuous_fst
  have hf : ContDiffOn ℝ ∞ (rhs L) S :=
    contDiffOn_snd.prodMk (hs.comp contDiffOn_fst (fun _ h => h))
  have hsol (a) : Soft.Solves (rhs L) T (fun t => shift a (u t)) := by
    intro t ht
    have hd := (shift a).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
    have hs : shift a (rhs L (u t)) = rhs L (shift a (u t)) :=
      Prod.ext rfl (he _ (hm t ht) a)
    rwa [hs] at hd
  have hmem (a) : MapsTo (fun t => shift a (u t)) (Icc 0 T) S := by
    intro t ht
    change translate a (u t).1 ∈ ball 0 r
    rw [mem_ball_zero_iff,translate_norm]
    exact mem_ball_zero_iff.mp (hm _ ht)
  have hj := joint_smooth_on (u := fun a t => shift a (u t)) ho hf hsol hmem
    ((smooth_orbit ha hx).prodMk (smooth_orbit ha hv))
  have h₁ := (eval (α := α) 0).contDiff.comp_contDiffOn hj.fst
  have h₂ := (eval (α := α) 0).contDiff.comp_contDiffOn hj.snd
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => val (u p.1).1 (0+p.2)) (Icc 0 T ×ˢ univ) at h₁
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => val (u p.1).2 (0+p.2)) (Icc 0 T ×ˢ univ) at h₂
  simp only [zero_add] at h₁ h₂
  exact ⟨contDiffOn_snd.add h₁,h₂⟩

theorem start_sheet (ha : α ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hs : ContDiffOn ℝ ∞ L (ball 0 r))
    (he : ∀ x ∈ ball (0:Jet α) r, ∀ a, translate a (L x) = L (translate a x))
    (hf : ∀ x ∈ ball (0:Jet α) r, ContDiff ℝ ∞ (positions x) → ∀ p,
      0 < jacAt x p ∧ Absolute K (positions x) p ∧ val (L x) p = F K (positions x) p)
    (φ : Potential) (hφ : Datum φ) : (times K φ).Nonempty := by
  have hv : ContDiff ℝ ∞ (u₀ φ) := Kernel.gradient_smooth hφ.1.2.1
  obtain ⟨v,hev⟩ := mem_jet ha (Kernel.gradient_periodic hφ.1.1) hv
  obtain ⟨T,hT,u,h0,hu,hm⟩ := short_path hr hs v
  have hx : ContDiff ℝ ∞ (val (u 0).1) := by
    rw [h0]
    exact (show ContDiff ℝ ∞ (fun _ : E => (0:E)) from contDiff_const)
  have hvs : ContDiff ℝ ∞ (val (u 0).2) := by rw [h0]; exact hev.symm ▸ hv
  obtain ⟨hxs,hvs'⟩ := near_smooth ha hs he hu hm hx hvs
  have hsub : Ico (0:ℝ) T ×ˢ (univ : Set E) ⊆ Icc 0 T ×ˢ univ :=
    Set.prod_mono Ico_subset_Icc_self Subset.rfl
  have hh (t) (ht : t ∈ Ico 0 T) := hf _ (hm t (Ico_subset_Icc_self ht))
    (hxs.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨Ico_subset_Icc_self ht,mem_univ _⟩))
  refine ⟨T,hT,sheet u,⟨?_,?_,hxs.mono hsub,hvs'.mono hsub,?_⟩,?_⟩
  · simp only [Initial,sheet,h0]
    exact ⟨funext fun q => add_zero q,hev⟩
  · intro t ht
    refine ⟨positions_lift _,val_periodic _,fun q => ?_⟩
    have hd := ((eval q).comp (ContinuousLinearMap.fst ℝ (Jet α) (Jet α))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hu t (Ico_subset_Icc_self ht))
    exact (hd.const_add q).mono Ico_subset_Icc_self
  · intro t ht q
    refine ⟨(hh _ ht q).2.1,?_⟩
    change HasDerivWithinAt _ (F K (positions (u t).1) q) _ _
    rw [← (hh _ ht q).2.2]
    exact (((eval q).comp (ContinuousLinearMap.snd ℝ (Jet α) (Jet α))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hu t (Ico_subset_Icc_self ht))).mono Ico_subset_Icc_self
  · intro t ht q
    change 0 < (fderiv ℝ (positions (u t).1) q).toLinearMap.det
    rw [(positions_deriv _ _).fderiv]
    exact (hh _ ht q).1

end ColdSheet.Three.Local
