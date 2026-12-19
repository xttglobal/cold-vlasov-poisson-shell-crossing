/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Dyadic
import ColdSheet.Three.Before.Matrix
import ColdSheet.Three.Torus
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # A dyadic proof of the embedding in Section 12

Start a forward difference with step one on a coordinate axis. It vanishes
by periodicity. Halving the step changes the slope by the second difference
at the new midpoint divided by the old step. -/

noncomputable section
open Filter Set
open scoped Topology
namespace ColdSheet.Three.Density

lemma seminorm_nonneg (g : Field) : 0 ≤ seminorm g :=
  tsum_nonneg fun j => modulus_nonneg g (scale_pos j).le

lemma diff_le_of_bounded {g : Field} {M : ℝ} (hb : ∀ q, ‖g q‖ ≤ M) (q v : E) :
    ‖secondDiff g q v‖ ≤ 4*M := by
  refine (norm_sub_le _ _).trans ?_
  have h := (norm_add_le _ _).trans (add_le_add (hb (q+v)) (hb (q-v)))
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith only [h, hb q]

lemma diff_le_modulus {g : Field} {M r : ℝ} (hb : ∀ q, ‖g q‖ ≤ M)
    (hr : 0 < r) (q v : E) (hv : ‖v‖ ≤ r) :
    ‖secondDiff g q v‖ ≤ r * modulus g r := by
  let S := {h : E // ‖h‖ ≤ r}
  letI : Nonempty S := ⟨⟨v,hv⟩⟩
  let d := fun x : E => fun h : S => ‖secondDiff g x h‖
  have hu (x : E) (h : S) : d x h ≤ 4*M := diff_le_of_bounded hb x h
  have h₁ : BddAbove (range (d q)) := ⟨4*M,forall_mem_range.mpr (hu q)⟩
  have h₂ : BddAbove (range (fun x => ⨆ h, d x h)) :=
    ⟨4*M,forall_mem_range.mpr (fun x => ciSup_le (hu x))⟩
  rw [modulus, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  exact (le_ciSup h₁ (⟨v,hv⟩ : S)).trans (le_ciSup h₂ q)

def step (g : Field) (x v : E) (j : ℕ) : E :=
  (scale j)⁻¹ • (g (x + scale j • v) - g x)

lemma step_delta (g : Field) (x v : E) (j : ℕ) :
    step g x v (j+1) - step g x v j =
      -(scale j)⁻¹ • secondDiff g (x + scale (j+1) • v) (scale (j+1) • v) := by
  have hs : scale (j+1) + scale (j+1) = scale j := by rw [scale_succ, add_halves]
  have hi : (scale (j+1))⁻¹ = 2 * (scale j)⁻¹ := by rw [scale_succ, inv_div, div_eq_mul_inv]
  rw [step, step, secondDiff, add_sub_cancel_right, add_assoc x, ← add_smul, hs, hi,
    neg_smul, mul_smul]
  simp only [smul_sub, smul_add, two_smul]
  abel

lemma step_le {g : Field} {M : ℝ} (hb : ∀ q, ‖g q‖ ≤ M) (x v : E) (hv : ‖v‖ = 1)
    (h0 : g (x+v) = g x) (j : ℕ) :
    ‖step g x v j‖ ≤ ∑ k ∈ Finset.range (j+1), modulus g (scale k) := by
  induction j with
  | zero =>
    simpa only [Nat.zero_add, step, scale, pow_zero, one_smul, h0, sub_self, smul_zero, norm_zero,
      Finset.sum_range_one] using modulus_nonneg g (scale_pos 0).le
  | succ j ih =>
    have h := scale_pos (j+1)
    have hn : ‖scale (j+1) • v‖ ≤ scale (j+1) := by
      rw [norm_smul, Real.norm_of_nonneg h.le, hv, mul_one]
    have hdiff := diff_le_modulus hb h (x + scale (j+1) • v) _ hn
    have hinc : ‖step g x v (j+1) - step g x v j‖ ≤ modulus g (scale (j+1)) := by
      rw [step_delta, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (scale_pos j).le]
      apply (inv_mul_le_iff₀ (scale_pos j)).mpr
      exact hdiff.trans (mul_le_mul_of_nonneg_right
        (by rw [scale_succ]; exact half_le_self (scale_pos j).le) (modulus_nonneg _ h.le))
    rw [Finset.sum_range_succ]
    have hm := (norm_sub_norm_le _ _).trans hinc
    linarith only [ih, hm]

lemma axis_period (i : Fin 3) : proj (axes i) = 0 := by
  funext k
  change ((axes i k : ℝ) : UnitAddCircle) = 0
  rw [axes, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  split
  · exact AddCircle.coe_period (1:ℝ)
  · exact AddCircle.coe_zero (1:ℝ)

lemma axial_derivative_le {g : Field} {M : ℝ} (hg : Periodic3 g) (hb : ∀ q, ‖g q‖ ≤ M)
    (hs : Summable fun j : ℕ => modulus g (scale j)) (x : E) (i : Fin 3) :
    ‖fderiv ℝ g x (axes i)‖ ≤ seminorm g := by
  by_cases hd : DifferentiableAt ℝ g x
  · have ht : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hl : Tendsto (step g x (axes i)) atTop (𝓝 (fderiv ℝ g x (axes i))) := by
      unfold step
      simpa only [scale, inv_pow, inv_inv, Function.comp_def] using
        (hd.hasFDerivAt.lim_real (axes i)).comp ht
    have h0 : g (x + axes i) = g x := hg _ _ (by rw [proj_add, axis_period, add_zero])
    exact le_of_tendsto' hl.norm fun j =>
      (step_le hb x _ (axes.norm_eq_one i) h0 j).trans
        (hs.sum_le_tsum _ (fun k _ => modulus_nonneg g (scale_pos k).le))
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply, norm_zero]
    exact seminorm_nonneg g

/-- Section 12.1, the derivative bound, with an explicit absolute constant. -/
theorem derivative_le_seminorm {g : Field} {M : ℝ}
    (hg : Periodic3 g) (hb : ∀ q, ‖g q‖ ≤ M)
    (hs : Summable fun j : ℕ => modulus g (scale j)) (x : E) :
    ‖fderiv ℝ g x‖ ≤ 3 * seminorm g := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (seminorm_nonneg _))
  intro v
  have hs' : ∑ i, v i • axes i = v := axes.sum_repr v
  calc
    _ = ‖∑ i, v i • fderiv ℝ g x (axes i)‖ := by
      conv_lhs => rw [← hs']
      simp only [map_sum, map_smul]
    _ ≤ ∑ _i : Fin 3, ‖v‖ * seminorm g := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (axial_derivative_le hg hb hs x i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end ColdSheet.Three.Density
