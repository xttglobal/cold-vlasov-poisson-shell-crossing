/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.TubeTotal
import ColdSheet.Three.Weak.MovingAnnulus

/-! # The tube bound on the crossing window -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.Weak
open Geometry Limit

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem late_tube (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (T : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      w.h ≤ 1 → MapClass X Y w T →
      ∀ (J : Set ℝ) (q : E) (P : ℝ → E) (r L : ℝ), Continuous P → exp 1 ≤ L → exp (-12*L) ≤ r →
      (∀ s ∈ J, ‖P s-Y.x s q‖ ≤ r) →
      (∀ s ∈ J, ∀ u ∈ J, ‖(P s-Y.x s q)-(P u-Y.x u q)‖ ≤ L^4*r*|s-u|) →
      ∀ b ∈ Ioc (0:ℝ) (10*r),
      (windowVol w.start T).real (tube Y P (J ∩ w.interval T) b) ≤ C*b^2*(r*log L+L*b) := by
  obtain ⟨δ,C,hδ,hδ1,hC,hann⟩ := moving_annulus hτ hc hi
  obtain ⟨ε,A,hε,hA,hspace⟩ := spatial_count hτ hc hi
  have hA' := mul_pos zero_lt_two hA
  refine ⟨min δ ε,tubeConstant (2*A) C δ,lt_min hδ hε,tubeConstant_pos hA' hC hδ,?_⟩
  intro w Y T hw hη hsm hw1 hy J q P r L hP hL hk hpos hvel b hb
  have hs := hspace w Y T hw (hη.trans (min_le_right _ _)) (hsm.trans (min_le_right _ _)) hy
  have ha := hann w Y T hw (hη.trans (min_le_left _ _)) (hsm.trans (min_le_left _ _)) hy
  let z := rep (proj q)
  let S := tube Y P (J ∩ w.interval T) b
  have hr := (exp_pos _).trans_le hk
  have hl (s : ℝ) (hs : s ∈ w.interval T) : Y.x s z = Y.x s q - q + z :=
    sub_eq_iff_eq_add.mp ((hy.2.1.1 s hs).1 z q (proj_rep _))
  have hbase (n : ℕ) :
      (windowVol w.start T).real (withinLabel S z n) ≤ (2*A)*scale n*b^2 := by
    have hstart : w.start ∈ w.interval T := ⟨le_rfl,hy.1.1⟩
    refine le_trans (spatial_strip (q := z) (S := withinLabel S z n) isClosed_Icc
      (regularity_continuousOn_x hy.2.1) hP hA hs one_pos (scale_pos n) hb.1 w.start ?_) (le_of_eq (by ring))
    exact fun _ h => ⟨h.1.1.2,h.1.2,h.2,short_time hy hw1 _ h.1.1.2 _ hstart⟩
  refine tube_total hL hk hb.1 hδ hδ1 hA' hC hbase ?_
  intro j hj
  have hR : scale j ∈ Ioc (0:ℝ) 1 :=
    ⟨scale_pos _,pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hbr : b ≤ 11*r := hb.2.trans (by linarith only [hr])
  have hu : 11*r ∈ Ioc 0 (δ*scale j) := ⟨by positivity,hj⟩
  have hsub (x) (hx : x ∈ labelAnn S z j) :
      x ∈ Geometry.shell Y (w.interval T) z (11*r) (scale j) ∧ td (P x.1) (Y.x x.1 x.2) ≤ b := by
    refine ⟨⟨⟨hx.1.1.2,?_⟩,hx.2⟩,hx.1.2⟩
    have hdist : td (P x.1) (Y.x x.1 z) ≤ r := by
      unfold td
      rw [lift_td_eq (hy.2.1.1 _ hx.1.1.2).1 (show proj z = proj q from proj_rep _)]
      exact (td_le_norm_sub _ _).trans (hpos _ hx.1.1.1)
    refine (td_triangle _ (P x.1) _).trans ?_
    rw [td_comm _ (P x.1)]
    exact (add_le_add (hx.1.2.trans hb.2) hdist).trans_eq (by ring)
  have h := ha z (rep_mem _) _ hR _ hu _ ⟨hb.1,hbr⟩ P hP _ hsub
  refine ⟨h.1,fun hu' => h.2 ?_⟩
  intro x hx y hy'
  rw [hl _ hx.1.1.2,hl _ hy'.1.1.2]
  rw [show P x.1 - (Y.x x.1 q-q+z) - (P y.1 - (Y.x y.1 q-q+z)) =
      (P x.1 - Y.x x.1 q) - (P y.1 - Y.x y.1 q) by abel]
  exact (hvel _ hx.1.1.1 _ hy'.1.1.1).trans (mul_le_mul_of_nonneg_right hu' (abs_nonneg _))

end ColdSheet.Three.Weak
