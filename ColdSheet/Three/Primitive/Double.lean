/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.KernelDiff
import ColdSheet.Three.Primitive.Hard
import ColdSheet.Three.Geometry.ContactCount

/-! # The hard tidal tensor and a second averaging on a smaller scale -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Weak
open Geometry

variable {Γ χ : Potential} {K : Field} {r C : ℝ}

lemma soft_change (hg : IsGreen Γ K) (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ x y : E, td x y ≤ r →
      ‖fderiv ℝ (softened K χ r) x - fderiv ℝ (softened K χ r) y‖ ≤ C*r/(r+td x 0)^4 := by
  obtain ⟨C,hC,hk⟩ := kernel_diff hg.2.1 (softBounds hg hχ) zero_le_one
  refine ⟨16*C,by positivity,?_⟩
  intro r hr x y hd
  let ρ := (r+td x 0)/2
  have hp := add_pos_of_pos_of_nonneg hr.1 (td_nonneg x 0)
  have hv : 0 < ρ := half_pos hp
  have hu : ρ ≤ r+td y 0 := by
    unfold ρ
    linarith only [hd,td_triangle x y 0,td_nonneg y 0]
  have h := (hk r hr x ρ hv (half_le_self hp.le)).2.2 y r hr.1 hu (by rwa [one_mul])
  refine h.2.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le) (pow_nonneg hv.le 3)).trans_eq ?_)
  unfold ρ
  field_simp
  <;> ring

theorem hard_average (hg : IsGreen Γ K) (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioo (0:ℝ) (1/4), ∀ κ ∈ Ioc (0:ℝ) r, ∀ x y v : E,
      ‖hard K r (x-y) v - ∫ z, bump χ κ (z-x) • fderiv ℝ (softened K χ r) (z-y) v ∂dq‖ ≤
        C*r/(r+td (x-y) 0)^4 * ‖v‖ := by
  obtain ⟨C,hC,hc⟩ := hard_bound hg hχ
  obtain ⟨D,hD,hd⟩ := soft_change hg hχ
  obtain ⟨_,_,hs⟩ := bump_bound hχ
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro r hr κ hκ x y v
  have hκ' : κ ∈ Ioo (0:ℝ) (1/4) := ⟨hκ.1,hκ.2.trans_lt hr.2⟩
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le.trans (by norm_num)⟩
  let b (z : E) := bump χ κ (z-x)
  let g (z : E) := fderiv ℝ (softened K χ r) (z-y) v
  let A := (C+D)*r/(r+td (x-y) 0)^4 * ‖v‖
  let W := hard K r (x-y) v
  have hc' := (bump_smooth hχ hκ').continuous
  have hm : (∫ z, b z ∂dq) = 1 := by
    simpa only [b,sub_eq_add_neg] using
      (integral_add_dq (f := bump χ κ) (Kernel.periodic_per _) hc' (-x)).trans (bump_mass hχ hκ')
  have hb : Integrable b dq := integrable_dq_cont (hc'.comp (continuous_id.sub continuous_const))
  have hg' : Continuous (fderiv ℝ (softened K χ r)) :=
    ((softBounds hg hχ).1 _ hr.1).continuous_fderiv (by simp)
  have hi : Integrable (fun z => b z • g z) dq := integrable_dq_cont
    ((hc'.comp (continuous_id.sub continuous_const)).smul
      ((hg'.comp (continuous_id.sub continuous_const)).clm_apply continuous_const))
  have hw : (∫ z, b z • W ∂dq) = W := by rw [integral_smul_const,hm,one_smul]
  change ‖W - ∫ z, b z • g z ∂dq‖ ≤ A
  rw [← hw,← integral_sub (hb.smul_const _) hi]
  refine (norm_integral_le_of_norm_le (hb.mul_const A) ?_).trans_eq
    (by rw [integral_mul_const,hm,one_mul])
  refine Eventually.of_forall fun z => ?_
  by_cases hz : b z = 0
  · simp [hz]
  have hb' : 0 ≤ b z := mul_nonneg (inv_nonneg.mpr (pow_nonneg hκ.1.le _)) (hχ.2.1 _)
  have hxz := ((hs κ hκ.1 z x).2 hz).trans hκ.2
  have hch := hd r hr' (x-y) (z-y) (by rwa [td_sub_right])
  have hd' := (norm_sub_le_norm_sub_add_norm_sub (hard K r (x-y))
    (fderiv ℝ (softened K χ r) (x-y)) (fderiv ℝ (softened K χ r) (z-y))).trans
      (add_le_add (hc r hr' (x-y)) hch)
  rw [← add_div,← add_mul] at hd'
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hb']
  exact mul_le_mul_of_nonneg_left ((hard K r (x-y) - fderiv ℝ (softened K χ r) (z-y)).le_of_opNorm_le
    hd' v) hb'

end ColdSheet.Three.Weak
