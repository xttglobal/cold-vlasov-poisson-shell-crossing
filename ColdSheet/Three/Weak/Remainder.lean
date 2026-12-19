/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Taylor

/-! # Pairwise Taylor inequality at two independent radii

The linear terms are cut off separately. In the annulus between the two
radii each surviving derivative is already bounded by the inverse square,
so a common singular integral with a moving mixed cut-off is unnecessary. -/
noncomputable section
open Set
namespace ColdSheet.Three.Weak
open Geometry

variable {K : Field} {Γ : Potential} {r l C κ R : ℝ}

private theorem competitor_near (hC : 0 < C) (hK : ∀ z, ‖K z‖ ≤ C * ((td z 0)^2)⁻¹)
    (w : E) (hw : td w 0 ≤ 10*R) :
    ‖outside K κ w‖ ≤ C * rivalCost κ R (td w 0) := by
  have hd : td w 0 ≤ 10 * min R 1 := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10)]
    exact le_min hw (by linarith only [td_le_one w 0])
  rw [outside,cut]
  split
  next hi =>
    rw [sub_self,norm_zero]
    exact mul_nonneg hC.le (rivalCost_nonneg _ _ _)
  next hi =>
    rw [sub_zero,rivalCost,if_pos ⟨lt_of_not_ge hi,hd⟩]
    exact hK w

private theorem comparison_near (hC : 0 < C)
    (hK : ∀ z, ‖K z‖ ≤ C * ((td z 0)^2)⁻¹)
    (hD : ∀ z, proj z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C / (td z 0)^3)
    (z w u v : E) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ l)
    (hR : 0 < R) (hd : td z 0 ≤ 8*R) (hw : ‖w-z‖ ≤ 2*R) :
    ‖outside K κ w - K z - (linear K z r u - linear K z l v)‖ ≤
      3*C * charge κ R (td z 0) (td w 0) := by
  have hnear : td w 0 ≤ 10*R := by
    linarith only [td_triangle w z 0,td_le_norm_sub w z,hw,hd]
  have href := refCost_near (by linarith only [hd,hR] : td z 0 ≤ 10*R)
    (td_le_one _ _) (td_nonneg _ _)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (competitor_near hC hK w hnear) (hK z)))
    ((norm_sub_le _ _).trans (add_le_add (linear_bound hC hD z hu)
      (linear_bound hC hD z hv)))).trans ?_)
  rw [charge,href]
  have hn := mul_nonneg hC.le (rivalCost_nonneg κ R (td w 0))
  linarith only [hn]

theorem pair_remainder (hg : IsGreen Γ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ κ r l : ℝ, 0 < κ → κ ≤ r → κ ≤ l →
      ∀ z u v : E, ‖u‖ ≤ r → ‖v‖ ≤ l →
      let w := z + (u-v)
      ‖outside K κ w - K z - (linear K z r u - linear K z l v)‖ ≤
        B * charge κ (max r l) (td z 0) (td w 0) := by
  obtain ⟨C,hC,hK,hD,hH⟩ := green_bounds hg
  refine ⟨3*C,by positivity,?_⟩
  intro κ r l hκ hkr hkl z u v hu hv w
  let R := max r l
  have hr : r ≤ R := le_max_left _ _
  have hl : l ≤ R := le_max_right _ _
  have hR := hκ.trans_le (hkr.trans hr)
  have he : w-z = u-v := add_sub_cancel_left _ _
  have hw : ‖w-z‖ ≤ 2*R := by
    rw [he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu.trans hr) (hv.trans hl))
  rcases le_or_gt (td z 0) (8*R) with hd | hd
  · exact comparison_near hC hK hD z w u v hu hv hR hd hw
  have hsep : κ < td w 0 := by
    rw [norm_sub_rev] at hw
    linarith only [td_triangle z w 0,td_le_norm_sub z w,hw,hd,hkr,hr,hR]
  rw [outside,cut,if_neg (not_le.mpr hsep),sub_zero,linear,linear,
    if_pos (by linarith only [hr,hd] : 8*r < td z 0),
    if_pos (by linarith only [hl,hd] : 8*l < td z 0),← map_sub,← he]
  refine (quadratic hg hC hH z w hR hd hw).trans ?_
  exact mul_le_mul (by linarith only [hC]) (le_add_of_nonneg_right (rivalCost_nonneg _ _ _))
    (refCost_nonneg _ _) (by positivity)

end ColdSheet.Three.Weak
