/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Propagate
import ColdSheet.Three.Local.Picard
import ColdSheet.Three.Local.Force
import ColdSheet.Three.Local.SmoothOrbit
import ColdSheet.Three.Local.Motion

/-! Translate both state components back to the origin, apply smooth dependence
on the initial translate, and evaluate there. All label derivatives are obtained
on the same time interval. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ColdSheet.Three.Local

variable {α δ : ℝ} {Γ K} {L : Jet α → Jet α}

abbrev State (α : ℝ) := Jet α × Jet α
def domain (α : ℝ) : Set (State α) := Prod.fst ⁻¹' good α
def shift (a : E) : State α →L[ℝ] State α := (translate a).prodMap (translate a)
def sheet (u : ℝ → State α) : Sheet :=
  ⟨fun t => positions (u t).1, fun t => val (u t).2⟩

theorem rhs_smooth (hs : ContDiffOn ℝ ∞ L (good α)) :
    ContDiffOn ℝ ∞ (rhs L) (domain α) :=
  contDiffOn_snd.prodMk (hs.comp contDiffOn_fst (fun _ h => h))

variable {u : ℝ → State α}

theorem shift_solves (hg : IsGreen Γ K) (hL : Represents K L)
    (hu : Soft.Solves (rhs L) δ u) (hm : MapsTo u (Icc 0 δ) (domain α)) (a : E) :
    Soft.Solves (rhs L) δ (fun t => shift a (u t)) := by
  intro t ht
  have hd := (shift a).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have he : shift a (rhs L (u t)) = rhs L (shift a (u t)) :=
    Prod.ext rfl (translate_force hg hL a (hm ht))
  rwa [he] at hd

theorem sheet_smooth (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1)
    (hs : ContDiffOn ℝ ∞ L (good α)) (hL : Represents K L)
    (hu : Soft.Solves (rhs L) δ u) (hm : MapsTo u (Icc 0 δ) (domain α))
    (hx : ContDiff ℝ ∞ (val (u 0).1)) (hv : ContDiff ℝ ∞ (val (u 0).2)) :
    ContDiffOn ℝ ∞ (Function.uncurry (sheet u).x) (Icc 0 δ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (sheet u).v) (Icc 0 δ ×ˢ univ) := by
  have ho : IsOpen (domain α) := (good_open α).preimage continuous_fst
  have hj := joint_smooth_on (u := fun a t => shift a (u t)) ho (rhs_smooth hs)
    (shift_solves hg hL hu hm) (fun a _ ht => good_translate a (hm ht))
    ((smooth_orbit hα hx).prodMk (smooth_orbit hα hv))
  have h₁ := (eval (α := α) 0).contDiff.comp_contDiffOn hj.fst
  have h₂ := (eval (α := α) 0).contDiff.comp_contDiffOn hj.snd
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => val (u p.1).1 (0+p.2)) (Icc 0 δ ×ˢ univ) at h₁
  change ContDiffOn ℝ ∞ (fun p : ℝ × E => val (u p.1).2 (0+p.2)) (Icc 0 δ ×ˢ univ) at h₂
  simp only [zero_add] at h₁ h₂
  exact ⟨contDiffOn_snd.add h₁,h₂⟩

theorem local_solution (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1)
    (hs : ContDiffOn ℝ ∞ L (good α)) (hL : Represents K L)
    (hu : Soft.Solves (rhs L) δ u) (hm : MapsTo u (Icc 0 δ) (domain α))
    (hx : ContDiff ℝ ∞ (val (u 0).1)) (hv : ContDiff ℝ ∞ (val (u 0).2)) :
    LocalMotion K (sheet u) δ := by
  obtain ⟨hxs,hvs⟩ := sheet_smooth hg hα hs hL hu hm hx hv
  have hsub : Ico (0:ℝ) δ ×ˢ (univ : Set E) ⊆ Icc 0 δ ×ˢ univ :=
    Set.prod_mono Ico_subset_Icc_self Subset.rfl
  refine ⟨?_,hxs.mono hsub,hvs.mono hsub,?_,?_⟩
  · intro t ht
    refine ⟨positions_lift _,val_periodic _,fun q => ?_⟩
    have hd := ((eval q).comp (ContinuousLinearMap.fst ℝ (Jet α) (Jet α))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hu t (Ico_subset_Icc_self ht))
    exact (hd.const_add q).mono Ico_subset_Icc_self
  · intro t ht q
    obtain ⟨ha,he⟩ := hL _ (hm (Ico_subset_Icc_self ht)) q
    refine ⟨ha,?_⟩
    change HasDerivWithinAt _ (F K (positions (u t).1) q) _ _
    rw [← he]
    exact (((eval q).comp (ContinuousLinearMap.snd ℝ (Jet α) (Jet α))).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hu t (Ico_subset_Icc_self ht))).mono Ico_subset_Icc_self
  · intro t ht q
    obtain ⟨j,hj,h⟩ := hm (Ico_subset_Icc_self ht)
    change 0 < (fderiv ℝ (positions (u t).1) q).toLinearMap.det
    rw [(positions_deriv _ _).fderiv]
    exact hj.trans_le (h q)

theorem uniform_time (hg : IsGreen Γ K) (hα : α ∈ Ioo (0:ℝ) 1)
    -- Hypothesis: static bounds and smoothness of the Lagrangian force in C¹,α.
    (h : LocalForceEstimate K) {M j : ℝ} (hM : 0 < M) (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x v : Jet α, ‖x‖ ≤ M → ‖v‖ ≤ M → (∀ p, j ≤ jacAt x p) →
      ContDiff ℝ ∞ (val x) → ContDiff ℝ ∞ (val v) →
      ∃ Y, LocalMotion K Y δ ∧ Y.x 0 = positions x ∧ Y.v 0 = val v := by
  obtain ⟨L,hs,hL,hb⟩ := h α hα
  obtain ⟨r,hr,hR⟩ := jac_radius α M j hj
  obtain ⟨B,hB,hb⟩ := hb (M+r) (j/2) (add_pos hM hr) (half_pos hj)
  refine ⟨r/(M+r+B),by positivity,?_⟩
  intro x v hx hv hjx hsx hsv
  have hgood : closedBall x r ⊆ good α :=
    fun y hy => ⟨j/2,half_pos hj,hR x hx hjx y hy⟩
  have hd : ∀ y ∈ closedBall x r, DifferentiableAt ℝ L y :=
    fun y hy => ((hs y (hgood hy)).contDiffAt ((good_open α).mem_nhds (hgood hy))).differentiableAt
      (by simp)
  have hm (y) (hy : y ∈ closedBall x r) : ‖y‖ ≤ M+r :=
    calc
      ‖y‖ ≤ ‖x‖ + ‖y-x‖ := by simpa using norm_add_le x (y-x)
      _ ≤ _ := add_le_add hx (mem_closedBall_iff_norm.mp hy)
  obtain ⟨u,h0,hu,hU⟩ := newton_ball hM hr hB hv hd
    (fun y hy => hb y (hm y hy) (hR x hx hjx y hy))
  have hdom : MapsTo u (Icc 0 (r/(M+r+B))) (domain α) := fun t ht =>
    hgood (mem_closedBall_iff_norm.mpr ((le_max_left _ _).trans (mem_closedBall_iff_norm.mp (hU ht))))
  refine ⟨sheet u,local_solution hg hα hs hL hu hdom (by rw [h0]; exact hsx)
    (by rw [h0]; exact hsv),?_,?_⟩ <;> simp only [sheet,h0]

end ColdSheet.Three.Local
