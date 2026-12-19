/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Spatial

/-! # Uniform two-dimensional spatial ball bounds with label localization -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Weak
open Geometry Limit

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ s t R b C δ : ℝ} {p q : E}

private lemma localized_same_center (hδ : 0 < δ) (hC : 0 < C) (hb : 0 < b)
    (hann : ∀ r ∈ Ioc (0:ℝ) 1, b ≤ δ*r → dq.real (spatialAnn Y s q r b) ≤ C * r * b^2)
    (hR : R ∈ Ioc (0:ℝ) 1) :
    dq.real {p | td p q ≤ R ∧ td (Y.x s p) (Y.x s q) ≤ b} ≤
      (8/δ^2 + 2*C)*R*b^2 := by
  let S := fun r => {p | td p q ≤ r ∧ td (Y.x s p) (Y.x s q) ≤ b}
  have hscale : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨n,hn⟩ := (hscale.eventually (gt_mem_nhds (div_pos hb hδ))).exists
  have hsmall (r : ℝ) (hr : 0 < r) (h : δ*r ≤ b) :
      dq.real (S r) ≤ (8/δ^2 + 2*C)*r*b^2 := by
    have hbox : dq.real (S r) ≤ (2*r)^3 := by
      refine (measureReal_mono ?_).trans (box_bound q hr)
      exact fun p hp i _ => Metric.mem_closedBall.mpr ((circle_le_td p q i).trans hp.1)
    have he : r^2 ≤ b^2/δ^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hδ),mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (mul_pos hδ hr).le h 2
    refine hbox.trans ((show (2*r)^3 ≤ 8/δ^2*r*b^2 from ?_).trans ?_)
    · exact (show (2*r)^3 = 8*r*r^2 by ring).le.trans
        ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hr.le) (sq_nonneg _)
  have hh (j : ℕ) (hj : j ≤ n) : ∀ r ∈ Ioc (0:ℝ) (scale j),
      dq.real (S r) ≤ (8/δ^2 + 2*C)*r*b^2 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro r hr
      exact hsmall r hr.1 (by rw [mul_comm]; exact (le_div_iff₀ hδ).mp (hr.2.trans hn.le))
    | of_succ j _ ih =>
      intro r hr
      rcases le_total (δ*r) b with h|h
      · exact hsmall r hr.1 h
      have hsub : S r ⊆ S (r/2) ∪ spatialAnn Y s q r b := by
        intro p hp
        rcases le_total (td p q) (r/2) with he|he
        · exact Or.inl ⟨he,hp.2⟩
        exact Or.inr ⟨⟨he,hp.1⟩,hp.2⟩
      have hh₁ := ih (r/2) ⟨half_pos hr.1,by rw [scale_succ]; exact div_le_div_of_nonneg_right hr.2 zero_le_two⟩
      have hh₂ := hann r ⟨hr.1,hr.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩ h
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        ((add_le_add hh₁ hh₂).trans ?_))
      have hp : 0 ≤ 8/δ^2 * r * b^2 := by have := hr.1; positivity
      linarith only [hp]
  exact hh 0 (Nat.zero_le _) R (by simpa only [scale,pow_zero] using hR)

theorem spatial_count (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → SpatialCount Y (w.interval t) C := by
  obtain ⟨δ,C,hδ,_,hC,hann⟩ := spatial_annulus hτ hc hi
  let B := 8/δ^2 + 2*C
  have hB : 0 < B := by unfold B; positivity
  refine ⟨δ,8*B,hδ,by positivity,?_⟩
  intro w Y t hw hη hsm hy s hs q y R b hR hb
  let S := {p | td p q ≤ R ∧ td (Y.x s p) y ≤ b}
  rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
  · change dq.real S ≤ _
    rw [he,measureReal_empty]; positivity
  let z := rep (proj p)
  have he : proj z = proj p := proj_rep _
  have he' := lift_td_eq (hy.2.1.1 s hs).1 he
  have hsub : S ⊆ {x | td x z ≤ min (2*R) 1 ∧ td (Y.x s x) (Y.x s z) ≤ 2*b} := by
    intro x hx
    have hx' : td x p ≤ 2*R := (td_triangle _ q _).trans (by
      rw [td_comm q,two_mul]; exact add_le_add hx.1 hp.1)
    have hy' : td (Y.x s x) (Y.x s p) ≤ 2*b := (td_triangle _ y _).trans (by
      rw [td_comm y,two_mul]; exact add_le_add hx.2 hp.2)
    refine ⟨le_min ?_ (td_le_one _ _),?_⟩
    · unfold td; rw [he]; exact hx'
    · unfold td; rw [he']; exact hy'
  have h := localized_same_center hδ hC (mul_pos zero_lt_two hb)
    (fun r hr hh => hann w Y t hw hη hsm hy s hs z (rep_mem _) r hr _ ⟨by positivity,hh⟩)
    (show min (2*R) 1 ∈ Ioc (0:ℝ) 1 from ⟨by positivity,min_le_right _ _⟩)
  refine (measureReal_mono hsub).trans (h.trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le)
    (sq_nonneg (2*b))).trans_eq (by unfold B; ring)

end ColdSheet.Three.Weak
