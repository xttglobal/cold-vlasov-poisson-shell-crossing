/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Quadrature
import ColdSheet.Three.Geometry.SoftTensor

/-! # The contact term vanishes at the observation label -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace ColdSheet.Three.BeforeTime
open Geometry Kernel
variable {χ : Potential} {Y f : Field} {x p : E}

lemma bump_zero (hχ : Mollifier χ) (hf : Continuous f) (hp : Periodic3 f) (hx : f x = 0) :
    Tendsto (fun ε => ∫ z, bump χ ε (x-z) • f z ∂dq) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) _ (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/4),Ioo_mem_nhdsGT hr] with ε hε hε'
  have hb := (bump_smooth hχ hε).continuous
  have ht : Continuous (fun z => bump χ ε (x-z)) := hb.comp (continuous_const.sub continuous_id)
  have hi := (integrable_dq_cont ht).mul_const (δ/2)
  have hmass : (∫ z, bump χ ε (x-z) ∂dq) = 1 := by
    rw [integral_sub_dq (show Periodic3 (bump χ ε) from periodic_per _) hb.measurable,bump_mass hχ hε]
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hi ?_) ?_
  · exact Eventually.of_forall fun z => by
      have hn : 0 ≤ bump χ ε (x-z) :=
        mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.1.le _)) (hχ.2.1 _)
      rw [norm_smul,Real.norm_of_nonneg hn]
      by_cases h : bump χ ε (x-z) = 0
      · rw [h,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ hn
      let w := center (proj (x-z))
      have hw : ‖w‖ ≤ ε := by
        by_contra! h'
        have hh : 1 < ‖ε⁻¹ • w‖ := by
          rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hε.1).le,one_lt_inv_mul₀ hε.1]
          exact h'
        exact h (show (ε^3)⁻¹*χ (ε⁻¹ • w) = 0 by rw [hχ.2.2.2.1 _ hh,mul_zero])
      have hpr : proj (x-w) = proj z := by rw [proj_sub,show proj w = _ from proj_center _,proj_sub,sub_sub_cancel]
      have hu := hr' (show dist (x-w) x < r by
        rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
        exact hw.trans_lt hε'.2)
      rw [hp _ _ hpr,hx,dist_zero_right] at hu
      exact hu.le
  · rw [integral_mul_const,hmass,one_mul]
    exact half_lt_self hδ

lemma label_bump_zero (hχ : Mollifier χ) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hj : ∀ u, 0 < ColdSheet.Three.jac Y u)
    (hf : Continuous f) (hp : Periodic3 f) (hx : f p = 0) :
    Tendsto (fun ε => ∫ u, bump χ ε (Y p-Y u) • f u ∂dq) (𝓝[>] 0) (𝓝 0) := by
  have hb := hy.bijective hc hj
  let g := f ∘ Function.invFun Y
  have hgc : Continuous g := hf.comp (smooth_inverse hc hj hb).continuous
  have hgp : Periodic3 g := fun x y h => hp _ _ ((hy.inv hb).proj_eq h)
  have hr := hy.rho_periodic hb
  have hs := rho_smooth hc hj hb
  have hp' : Periodic3 (rho Y • g) :=
    fun x y h => congrArg₂ (· • ·) (hr _ _ h) (hgp _ _ h)
  have hz : (rho Y • g) (Y p) = 0 := by
    change rho Y (Y p) • f (Function.invFun Y (Y p)) = 0
    rw [Function.leftInverse_invFun hb.1 p,hx,smul_zero]
  refine (bump_zero hχ (hs.continuous.smul hgc) hp' hz).congr' (Eventually.of_forall fun ε => ?_)
  have hper : Periodic3 (fun z => bump χ ε (Y p-z) • g z) := fun x y h =>
    congrArg₂ (· • ·) (periodic_per _ _ _ (by rw [proj_sub,proj_sub,h])) (hgp _ _ h)
  have he := integral_rho hy (hc.differentiable (by simp)) hb hj hper
  have hg (u) : g (Y u) = f u := congrArg f (Function.leftInverse_invFun hb.1 _)
  simp_rw [hg] at he
  refine Eq.trans ?_ he.symm
  exact integral_congr_ae (Eventually.of_forall fun z => smul_comm (bump χ ε (Y p-z)) (rho Y z) (g z))

end ColdSheet.Three.BeforeTime
