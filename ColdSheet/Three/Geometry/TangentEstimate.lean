/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.TangentTime
import ColdSheet.Three.Geometry.BallCount
import ColdSheet.Three.Kernel.Bounds

/-! # The tangential estimate of Section 6
All constants below are independent of softening and of the length of
the crossing window. No equation for either interpolating map is used.
-/
noncomputable section
open MeasureTheory Set
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ Γ χ : Potential} {X Y : Sheet} {w : Window} {τ β Q t : ℝ}

lemma class_gradient (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ →
      w.C₀ * w.h ≤ 1 → MapClass X Y w t → ∀ s ∈ w.interval t,
      (∀ u, ‖A Y s u‖ ≤ M) ∧ ∀ p q, td (Y.x s p) (Y.x s q) ≤ M * td p q := by
  obtain ⟨R,hR,hbound⟩ := endpoint_bound hτ hi
  obtain ⟨u,hu,hcl⟩ := (hbound.and (uniform_A hi 1 one_pos)).exists
  refine ⟨R+2,by positivity, fun w Y t hw hsm hy s hs => ?_⟩
  have hb (q) : ‖A Y s q‖ ≤ R + 2 := by
    have h₁ := (class_close hτ hc hi hw hy hs q).trans hsm
    have h₂ := norm_sub_norm_le (A X τ q) (A X u q)
    rw [norm_sub_rev] at h₂
    linarith only [hu q,hcl q,h₁,h₂,norm_nonneg (Y.x s q - X.x τ q),
      norm_sub_norm_le (A Y s q) (A X τ q)]
  refine ⟨hb,lift_td_lip (hy.2.1.1 s hs).1 ?_⟩
  exact fun p q => (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hy.2.1.2.1 s hs x) (fun x _ => hb x) (mem_univ q) (mem_univ p)

lemma class_slice (hy : MapClass X Y w t) (hb : β ≤ w.aMin) (hq : w.BStar ≤ Q)
    {s} (hs : s ∈ w.interval t) :
    β ≤ w.α s ∧ w.α s ≤ 1/2 ∧ ContDiff ℝ 1 (Y.x s) ∧ HolderBound (A Y s) (w.α s) Q := by
  obtain ⟨ha,_,_,hA,_⟩ := hy.2.2.2.2.2.2 s hs
  exact ⟨hb.trans ha.1,ha.2.trans hy.2.2.2.2.1.le,
    contDiff_one_iff_fderiv.mpr ⟨hy.2.1.2.1 s hs,
      continuous_of_holder (hy.2.2.2.1.trans_le ha.1) hA⟩,
    fun p q => (hA p q).trans (mul_le_mul_of_nonneg_right hq
      (Real.rpow_nonneg (td_nonneg _ _) _))⟩

theorem tangent_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ Ioc (0:ℝ) 1, ∀ Q : ℝ, 0 ≤ Q → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (ε : ℝ), w.τ = τ → w.η ≤ δ →
      w.C₀*w.h ≤ δ → w.h ≤ 1 → β ≤ w.aMin → w.BStar ≤ Q → ε ∈ Ioc (0:ℝ) 1 →
      ∀ Y U f t b B B', LinearData K χ X Y U w f t ε b B B' →
      ∀ p q, 0 < td p q →
      let V := tanForce (softened K χ ε) Y U w t f
      ‖V p - V q‖ ≤ C * B * Λ w t f (td p q) := by
  obtain ⟨δ₁,D,hδ₁,hD,hcount⟩ := ball_count hτ hc hi
  obtain ⟨δ₂,R,hδ₂,hR,hrec⟩ := recover_uniform hτ hc hi
  obtain ⟨M,hM,hgrad⟩ := class_gradient hτ hc hi
  refine ⟨min δ₁ (min δ₂ 1),by positivity,?_⟩
  intro β hb Q hQ
  obtain ⟨L,hL,hgrade⟩ := graded_radius_bound hD hb.1 hb.2
  have hs := softBounds hg hχ
  obtain ⟨C,hC,hkernel⟩ := kernel_diff hg.2.1 hs hM
  let T := tanCost M (C*(1+M)) R Q
  have hT : 0 < T := tanCost_pos hM (by positivity) hR hQ
  refine ⟨T*(2*L),by positivity,?_⟩
  intro w ε hw hη hsm hlen hmin hmax hε Y U f t b B B' h p q hd
  have hy := h.2.2.2.2.1
  have hbB := h.2.2.1
  have hsm' := le_min_iff.mp hsm
  have hsm'' := le_min_iff.mp hsm'.2
  have hcount' := hcount w Y t hw (le_min_iff.mp hη).1 hsm'.1 hlen hy
  have hr := hrec w Y t hw hsm''.1 hy
  have hj (s) (hs : s ∈ w.interval t) (u) := ((hr s hs).1 u).1
  have hk : ContDiff ℝ 1 (softened K χ ε) := (hs.1 ε hε.1).of_le (by simp)
  dsimp only
  rw [mul_right_comm T (2*L) B]
  refine tan_time h hk hj hε (mul_nonneg hT.le hbB) hL.le hd
    (hgrade w t Y hy.2.1 hcount' ε hε p q) ?_
  intro s hmem
  obtain ⟨hba,ha,hf,hA⟩ := class_slice hy hmin hmax hmem
  obtain ⟨hL',hlip⟩ := hgrad w Y t hw hsm''.2 hy s hmem
  have hu : Continuous (U s) := h.2.2.2.2.2.2.1.comp_continuous
    (continuous_const.prodMk continuous_id) (fun u => ⟨hmem,mem_univ u⟩)
  have hrc : Continuous (fun u => recover (A Y s u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (recover_smooth (hj s hmem u)).continuousAt.comp
      (continuous_of_holder (hb.1.trans_le hba) hA).continuousAt
  exact tan_slice_bound hk (softened_periodic hg.2.1 χ ε) hf (hy.2.1.1 s hmem).1
    hM hC.le hR.le hQ hbB hb.1 hba ha hε hL' hlip hA hrc
    (fun u => ((hr s hmem).1 u).2) (hr s hmem).2 hu
    (h.2.2.2.2.2.2.2.1 s hmem).1 (hkernel ε hε) hd

end ColdSheet.Three.Geometry
