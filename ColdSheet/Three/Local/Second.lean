/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.HolderFromSecond

/-! A second difference estimate of order 1+α implies differentiability.
Parallelograms give additivity of the limiting first difference. -/
noncomputable section
open Set Filter Real ColdSheet.Three.Density
open scoped Topology
namespace ColdSheet.Three.Local

variable {g : Field} {α A : ℝ}

theorem scaled_second (hα : 0 < α) (hA : 0 ≤ A)
    (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖ ^ α)
    (p v : E) (j : ℕ) :
    ‖(scale j)⁻¹ • secondDiff g p (scale j • v)‖ ≤
      A * ‖v‖ * ‖v‖^α * (((2:ℝ)⁻¹)^α)^j := by
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,
    inv_mul_le_iff₀ (scale_pos j)]
  refine (hb _ _).trans_eq ?_
  have he : (scale j)^α = (((2:ℝ)⁻¹)^α)^j := by
    have hh : (0:ℝ) ≤ 2⁻¹ := by norm_num
    rw [scale,← rpow_natCast_mul hh,mul_comm (j:ℝ),rpow_mul_natCast hh]
  rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le,
    mul_rpow (scale_pos _).le (norm_nonneg _),he]
  ring

theorem step_limit (hα : 0 < α) (hA : 0 ≤ A)
    (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖ ^ α) (x v : E) :
    ∃ a : E, Tendsto (step g x v) atTop (𝓝 a) ∧
      ‖g (x+v)-g x-a‖ ≤ A * ‖v‖ * ‖v‖^α * stepFactor α := by
  let c := ((2:ℝ)⁻¹)^α
  have hc : c < 1 := rpow_lt_one (by norm_num) (by norm_num) hα
  have hstep (j : ℕ) : dist (step g x v j) (step g x v (j+1)) ≤
      A * ‖v‖ * ‖v‖^α * c^j := by
    rw [dist_comm,dist_eq_norm,step_delta,norm_smul,norm_neg,norm_inv,
      Real.norm_of_nonneg (scale_pos j).le,inv_mul_le_iff₀ (scale_pos j)]
    have hle : ‖scale (j+1) • v‖ ≤ scale j * ‖v‖ := by
      rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le,scale_succ]
      exact mul_le_mul_of_nonneg_right (half_le_self (scale_pos j).le) (norm_nonneg _)
    refine (second_up_to hα hA hb _ _ hle).trans_eq ?_
    have he : (scale j)^α = c^j := by
      have hh : (0:ℝ) ≤ 2⁻¹ := by norm_num
      rw [scale,← rpow_natCast_mul hh,mul_comm (j:ℝ),rpow_mul_natCast hh]
    rw [mul_rpow (scale_pos _).le (norm_nonneg _),he]
    ring
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hc hstep)
  refine ⟨a,ha,?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _ hc hstep ha
  rw [dist_eq_norm,show step g x v 0 = g (x+v)-g x by simp [step,scale],div_eq_mul_inv] at h
  exact h

theorem second_differentiable (hc : Continuous g) (hα : 0 < α) (hA : 0 ≤ A)
    (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖ ^ α) : Differentiable ℝ g := by
  intro x
  choose D hD he using fun v => step_limit hα hA hb x v
  have hadd (u v : E) : D (u+v) = D u + D v := by
    let m := (2:ℝ)⁻¹ • (u+v)
    let w := (2:ℝ)⁻¹ • (u-v)
    have hs : Tendsto (fun j => (scale j)⁻¹ • secondDiff g (x+scale j • m) (scale j • w))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun j => scaled_second hα hA hb _ w j) ?_
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ ((2:ℝ)⁻¹)^α by positivity)
        (rpow_lt_one (by norm_num) (by norm_num) hα)).const_mul (A * ‖w‖ * ‖w‖^α)
    have hl := ((hD u).add (hD v)).sub ((hD (u+v)).comp (tendsto_add_atTop_nat 1))
    have hz : D u + D v - D (u+v) = 0 := by
      refine tendsto_nhds_unique hl (hs.congr' (Eventually.of_forall fun j => ?_))
      simp only [Function.comp_apply,secondDiff,step,scale_succ]
      rw [add_assoc,← smul_add,show m+w = u by unfold m w; module,
        add_sub_assoc x (scale j • m) (scale j • w),← smul_sub,show m-w = v by unfold m w; module,
        show (scale j / 2) • (u+v) = scale j • m by unfold m; rw [smul_smul,div_eq_mul_inv],
        inv_div,div_eq_mul_inv]
      module
    exact (sub_eq_zero.mp hz).symm
  have h0 : D 0 = 0 := by simpa using hadd 0 0
  let d : E →+ E := ⟨⟨D,h0⟩,hadd⟩
  have ht : ContinuousAt (fun v : E => A * ‖v‖^α * stepFactor α) 0 := by
    have hv : 0 ≤ α := hα.le
    fun_prop
  have hlittle : (fun v => g (x+v) - g x - d v) =o[𝓝 0] (fun v => v) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h' : A * ‖(0:E)‖ ^ α * stepFactor α < ε := by simpa [zero_rpow hα.ne'] using hε
    filter_upwards [ht.eventually (gt_mem_nhds h')] with v hv
    exact (he v).trans (by rw [show A*‖v‖*‖v‖^α*stepFactor α =
      A*‖v‖^α*stepFactor α*‖v‖ by ring]; exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _))
  have hd : Continuous d := by
    apply continuous_of_continuousAt_zero
    have h' := hlittle.trans_tendsto (tendsto_id : Tendsto (fun v : E => v) (𝓝 0) (𝓝 0))
    have hg : Tendsto (fun v : E => g (x+v)-g x) (𝓝 0) (𝓝 0) := by
      simpa using ((hc.tendsto x).comp (show Tendsto (fun v : E => x+v) (𝓝 0) (𝓝 x) by
        simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto (fun v : E => v) (𝓝 0) (𝓝 0)))).sub_const (g x)
    simpa only [ContinuousAt,sub_sub_cancel,sub_zero,map_zero] using hg.sub h'
  let l : Mat := ⟨d.toRealLinearMap hd,hd⟩
  have hh : HasFDerivAt g l x := hasFDerivAt_iff_isLittleO_nhds_zero.mpr hlittle
  exact hh.differentiableAt

end ColdSheet.Three.Local
