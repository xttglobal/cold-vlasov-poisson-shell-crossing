/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.EarlyCount
import ColdSheet.Three.Geometry.ContactCount

/-! The initial co-Lipschitz bound is global on the torus. It treats
initial contacts between distinct charts exactly like local contacts. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ t s ε r d M L : ℝ} {p q : E}

lemma edge_start_lower (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → 0 ≤ w.start →
      w.cStar ≤ k → 0 < w.h → MapClass X Y w t →
      ∀ p q, k * w.h * td p q ≤ td (Y.x w.start p) (Y.x w.start q) := by
  obtain ⟨k,hk,hl⟩ := lower_pre hτ hc hi
  refine ⟨k/4,by positivity,?_⟩
  intro w Y t hw hs hstar hh hy
  have he : τ - w.start = w.h/2 := by unfold Window.start; rw [hw]; ring
  have hs' : w.start ∈ Ico 0 τ := ⟨hs, sub_pos.mp (he.symm ▸ half_pos hh)⟩
  have hs'' : w.start ∈ w.interval t := left_mem_Icc.mpr hy.1.1
  refine perturb_lower (hc.1.2.1 _ hs').1 (hy.2.1.1 _ hs'').1
    ((smooth_slice hc hs').differentiable one_ne_zero) (hy.2.1.2.1 _ hs'') ?_ ?_
  · rw [show 2*(k/4*w.h) = k*(τ-w.start) by rw [he]; ring]
    exact hl _ hs'
  · intro p
    exact (hy.2.2.2.2.2.1 p).trans (mul_le_mul_of_nonneg_right hstar hh.le)

lemma edge_velocity (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ 1 →
      MapClass X Y w t → ∀ s ∈ w.interval t, ∀ p q,
      ‖Y.v s p - Y.v s q‖ ≤ L * td p q := by
  obtain ⟨M,hM,_,hv⟩ := endpoint_lipschitz hτ hc hi
  refine ⟨1+M,by positivity,?_⟩
  intro w Y t hw hη hy s hs
  apply periodic_lip (hy.2.1.1 _ hs).2.1
  intro p q
  have he := class_velocity hτ hc hi hw hy hs p q
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm] at he
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (X.v τ p-X.v τ q)).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))) (hv p q))

lemma edge_gap (hy : MapClass X Y w t) (hs : s ∈ w.interval t)
    (hv : ∀ s ∈ w.interval t, ∀ p q, ‖Y.v s p-Y.v s q‖ ≤ L*td p q) (p q : E) :
    td (Y.x w.start p) (Y.x w.start q) ≤ td (Y.x s p) (Y.x s q) +
      L * ((s-w.start)*td p q) := by
  have hu : w.start ∈ w.interval t := left_mem_Icc.mpr hy.1.1
  have hd (u : ℝ) (h : u ∈ w.interval t) : HasDerivWithinAt (fun a => gap Y a p q)
      (Y.v u p-Y.v u q) (w.interval t) u :=
    ((hy.2.1.1 u h).2.2 p).sub ((hy.2.1.1 u h).2.2 q)
  have hg := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u h => hv u h p q) hu hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1),mul_assoc,mul_comm (td p q)] at hg
  exact td_gap_change hg

theorem edge_start_scale (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℝ, 0 < M → ∃ H : ℝ, 0 < H ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → 0 ≤ w.start →
      w.cStar ≤ δ → w.η ≤ δ → 0 < w.h → MapClass X Y w t →
      ∀ (q : E) (r ε d : ℝ), 0 < ε → 0 < d → ∀ z ∈ shell Y (w.interval t) q ε r,
        (z.1-w.start)*td z.2 q ≤ M*d → w.h*r ≤ H*(ε+d) := by
  obtain ⟨k,hk,hk'⟩ := edge_start_lower hτ hc hi
  obtain ⟨L,hL,hv⟩ := edge_velocity hτ hc hi
  refine ⟨min k 1,by positivity,?_⟩
  intro M hM
  refine ⟨2*(1+L*M)/k,by positivity,?_⟩
  intro w Y t hw hs hstar hη hh hy q r ε d he hd z hz hz'
  have hl := hk' w Y t hw hs (le_min_iff.mp hstar).1 hh hy z.2 q
  have hg := edge_gap hy hz.1.1 (hv w Y t hw (le_min_iff.mp hη).2 hy) z.2 q
  have hlow := mul_le_mul_of_nonneg_left hz.2.1 (mul_pos hk hh).le
  have hhigh := hl.trans (hg.trans (add_le_add hz.1.2 (mul_le_mul_of_nonneg_left hz' hL.le)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith only [hlow.trans hhigh,hd,mul_pos (mul_pos hL hM) he]

end ColdSheet.Three.Geometry
