/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Embedding
import ColdSheet.Three.Before.Periodic
import ColdSheet.Three.Geometry.Distance
import Mathlib.Tactic.Module

/-! # From second differences to Hölder control of the derivative

At a fixed scale the mixed increment of a parallelogram is the difference
of the second differences along its two diagonals. The cost of replacing
each first increment by a derivative is a geometric series. -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three.Density

variable {g : Field} {α A : ℝ}

def stepFactor (α : ℝ) := (1 - ((2:ℝ)⁻¹)^α)⁻¹

lemma stepFactor_pos (hα : 0 < α) : 0 < stepFactor α :=
  inv_pos.mpr (sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hα))

lemma second_up_to (hα : 0 < α) (hA : 0 ≤ A)
    (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖ ^ α)
    {s : ℝ} (p v : E) (hs : ‖v‖ ≤ s) : ‖secondDiff g p v‖ ≤ A * s * s^α :=
  (hb _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hA)
    (rpow_le_rpow (norm_nonneg _) hs hα.le) (rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg hA ((norm_nonneg _).trans hs)))

lemma step_error_at (hd : Differentiable ℝ g) (hα : 0 < α) (hA : 0 ≤ A) (x : E)
    (hb : ∀ v : E, ‖secondDiff g (x+v) v‖ ≤ A * ‖v‖ * ‖v‖ ^ α) (v : E) :
    ‖fderiv ℝ g x v - (g (x+v)-g x)‖ ≤ A * ‖v‖ * ‖v‖^α * stepFactor α := by
  let c := ((2:ℝ)⁻¹)^α
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c < 1 := rpow_lt_one (by norm_num) (by norm_num) hα
  have hstep (j : ℕ) : ‖step g x v (j+1) - step g x v j‖ ≤ A * ‖v‖ * ‖v‖^α * c^j := by
    rw [step_delta,norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg (scale_pos j).le]
    refine (inv_mul_le_iff₀ (scale_pos j)).mpr ?_
    have hle : ‖scale (j+1) • v‖ ≤ scale j * ‖v‖ := by
      rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le,scale_succ]
      exact mul_le_mul_of_nonneg_right (half_le_self (scale_pos j).le) (norm_nonneg _)
    have harr := mul_le_mul (mul_le_mul_of_nonneg_left hle hA)
      (rpow_le_rpow (norm_nonneg _) hle hα.le) (rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg hA ((norm_nonneg _).trans hle))
    refine ((hb _).trans harr).trans_eq ?_
    have he : (scale j)^α = c^j := by
      have hh : (0:ℝ) ≤ 2⁻¹ := by norm_num
      rw [scale,← rpow_natCast_mul hh,mul_comm (j:ℝ),rpow_mul_natCast hh]
    rw [mul_rpow (scale_pos _).le (norm_nonneg _),he]
    ring
  have hsum (n : ℕ) : ‖step g x v n - (g (x+v)-g x)‖ ≤
      A * ‖v‖ * ‖v‖^α * ∑ j ∈ Finset.range n, c^j := by
    induction n with
    | zero => simp [step,scale]
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,add_comm (_ * ∑ j ∈ Finset.range n, c^j)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (step g x v n) _).trans
        (add_le_add (hstep n) ih)
  have ht : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hl : Tendsto (step g x v) atTop (𝓝 (fderiv ℝ g x v)) := by
    unfold step
    simpa only [scale,inv_pow,inv_inv,Function.comp_def] using
      ((hd x).hasFDerivAt.lim_real v).comp ht
  refine le_of_tendsto' ((hl.sub_const (g (x+v)-g x)).norm) fun n =>
    (hsum n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold stepFactor
  rw [← tsum_geometric_of_lt_one hc hc']
  exact (summable_geometric_of_lt_one hc hc').sum_le_tsum _ (fun i _ => pow_nonneg hc i)

lemma step_error (hd : Differentiable ℝ g) (hα : 0 < α) (hA : 0 ≤ A)
    (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖ ^ α) (x v : E) :
    ‖fderiv ℝ g x v - (g (x+v)-g x)‖ ≤ A * ‖v‖ * ‖v‖^α * stepFactor α :=
  step_error_at hd hα hA x (fun u => hb _ u) v

lemma mixed_difference (hα : 0 < α) (hA : 0 ≤ A)
    (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖ ^ α)
    (p q h : E) (hh : ‖h‖ = ‖p-q‖) :
    ‖(g (p+h)-g p) - (g (q+h)-g q)‖ ≤ 2 * (A * ‖p-q‖ * ‖p-q‖^α) := by
  let m := (2:ℝ)⁻¹ • (p+q+h)
  let a := (2:ℝ)⁻¹ • (p-q+h)
  let b := (2:ℝ)⁻¹ • (p-q-h)
  have he : (g (p+h)-g p) - (g (q+h)-g q) = secondDiff g m a - secondDiff g m b := by
    rw [secondDiff,secondDiff,show m+a = p+h by unfold m a; module,
      show m-a = q by unfold m a; module,show m+b = p by unfold m b; module,
      show m-b = q+h by unfold m b; module]
    abel
  have hhalf (z : E) (hz : ‖z‖ ≤ ‖p-q‖ + ‖h‖) : ‖(2:ℝ)⁻¹ • z‖ ≤ ‖p-q‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    linarith only [hz,hh]
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (second_up_to hα hA hb m a (hhalf _ (norm_add_le _ _)))
    (second_up_to hα hA hb m b (hhalf _ (norm_sub_le _ _))))

theorem holder_of_second (hd : Differentiable ℝ g) (hp : Periodic3 g)
    (hα : 0 < α) (hA : 0 ≤ A) (hb : ∀ p v : E, ‖secondDiff g p v‖ ≤ A * ‖v‖ * ‖v‖^α) :
    HolderBound (fderiv ℝ g) α ((2+2*stepFactor α)*A) := by
  intro x q
  obtain ⟨p,he,hn⟩ := Geometry.nearest x q
  rw [← hp.derivative _ _ he,← hn]
  have hc := stepFactor_pos hα
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · positivity
  intro v hv
  by_cases heq : p = q
  · rw [heq,sub_self,ContinuousLinearMap.zero_apply,norm_zero]
    positivity
  let h := ‖p-q‖ • v
  have hh : ‖h‖ = ‖p-q‖ := by unfold h; rw [norm_smul,norm_norm,hv,mul_one]
  have herr (z) := step_error hd hα hA hb z h
  have hm := mixed_difference hα hA hb p q h hh
  apply (mul_le_mul_iff_right₀ (norm_sub_pos_iff.mpr heq)).mp
  rw [ContinuousLinearMap.sub_apply,← Real.norm_of_nonneg (norm_nonneg (p-q))] -- scale
  rw [← norm_smul,smul_sub,← map_smul,← map_smul,norm_norm]
  change ‖fderiv ℝ g p h - fderiv ℝ g q h‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g (p+h)-g p) _).trans
    ((add_le_add (herr p) (norm_sub_le_norm_sub_add_norm_sub _ (g (q+h)-g q) _)).trans ?_)
  rw [norm_sub_rev _ (fderiv ℝ g q h)]
  refine (add_le_add le_rfl (add_le_add hm (herr q))).trans_eq ?_
  rw [hh]
  ring

end ColdSheet.Three.Density
