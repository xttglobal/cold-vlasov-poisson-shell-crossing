/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Soft.IntegralEquation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Linear evolution on a unit interval
The exponential weight gives a geometric bound on the powers of the integral
operator. Its resolvent therefore depends smoothly on the coefficient curve. -/
noncomputable section
open Set Filter Real OAI.WeakMTWGlobalSupport.SmoothCurveComposition
  OAI.WeakMTWGlobalSupport.SmoothODE
open scoped unitInterval ContDiff
namespace ColdSheet.Three.Approx
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def volterra (L : C(I,H →L[ℝ] H)) : C(I,H) →L[ℝ] C(I,H) :=
  integralOperator.comp (pointwiseOperator L)

lemma power_bound (L : C(I,H →L[ℝ] H)) (u : C(I,H)) (n : ℕ) (t : I) :
    ‖(((volterra L)^n) u) t‖ ≤ (1/2:ℝ)^n * ‖u‖ * exp (2 * ‖L‖ * (t:ℝ)) := by
  induction n generalizing t with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply, one_mul]
    exact (u.norm_coe_le_norm t).trans <| le_mul_of_one_le_right (norm_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg (by positivity) t.2.1))
  | succ n ih =>
    let F (s : ℝ) := (1/2:ℝ)^(n+1) * ‖u‖ * exp (2 * ‖L‖ * s)
    let g (s : ℝ) := ‖L‖ * ((1/2:ℝ)^n * ‖u‖ * exp (2 * ‖L‖ * s))
    have hd (s : ℝ) : HasDerivAt F (g s) s := by
      dsimp [F,g]
      convert! (((hasDerivAt_id' s).const_mul (2 * ‖L‖)).exp.const_mul
        ((1/2:ℝ)^(n+1) * ‖u‖)) using 1
      ring
    have hg : Continuous g := by unfold g; fun_prop
    have hi := hg.intervalIntegrable 0 (t:ℝ) (μ := MeasureTheory.volume)
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    change ‖∫ s in (0:ℝ)..(t:ℝ), L (projIcc 0 1 zero_le_one s)
      ((((volterra L)^n) u) (projIcc 0 1 zero_le_one s))‖ ≤ F t
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_ hi) ?_
    · filter_upwards with s hs
      let r : I := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
      rw [projIcc_of_mem zero_le_one r.2]
      exact ((L r).le_opNorm _).trans (mul_le_mul (L.norm_coe_le_norm r)
        (ih r) (norm_nonneg _) (norm_nonneg L))
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
        (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s) hi]
      exact sub_le_self _ (by unfold F; positivity)

lemma power_op (L : C(I,H →L[ℝ] H)) (n : ℕ) :
    ‖(volterra L)^n‖ ≤ (1/2:ℝ)^n * exp (2*‖L‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    refine (power_bound L u n t).trans ?_
    rw [mul_right_comm _ (exp _)]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) t.2.2)) (by positivity)

private lemma unit_of_geom {R : Type} [NormedRing R] [CompleteSpace R]
    (x : R) (g : ℕ → ℝ) (hg : Summable g) (hb : ∀ n : ℕ, ‖x^n‖ ≤ g n) :
    IsUnit (1-x) := by
  have hs : Summable (fun n : ℕ => x^n) := Summable.of_norm_bounded hg hb
  exact ⟨⟨1-x,∑' n : ℕ, x^n,hs.one_sub_mul_tsum_pow,hs.tsum_pow_mul_one_sub⟩,rfl⟩

lemma volterra_unit (L : C(I,H →L[ℝ] H)) : IsUnit (1-volterra L) := by
  have hg : Summable (fun n : ℕ => (1/2:ℝ)^n * exp (2*‖L‖)) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_right _
  exact unit_of_geom (volterra L) _ hg (power_op L)

def solve (h : H) (L : C(I,H →L[ℝ] H)) : C(I,H) :=
  Ring.inverse (1-volterra L) (ContinuousMap.const I h)

private lemma inverse_smooth {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {x : R} (hx : IsUnit x) : ContDiffAt ℝ ∞ Ring.inverse x :=
  contDiffAt_ringInverse ℝ hx.unit

lemma solve_smooth (h : H) : ContDiff ℝ ∞ (solve h) := by
  let D : C(I,H →L[ℝ] H) →L[ℝ] (C(I,H) →L[ℝ] C(I,H)) := pointwiseOperator
  have hD := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(I,H →L[ℝ] H))
    (F := C(I,H) →L[ℝ] C(I,H)) (n := ∞) D
  have hv : ContDiff ℝ ∞ (volterra (H := H)) :=
    (contDiff_const (c := (integralOperator : C(I,H) →L[ℝ] C(I,H)))).clm_comp hD
  have hi : ContDiff ℝ ∞ (fun L : C(I,H →L[ℝ] H) => Ring.inverse (1-volterra L)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro L
    have hf : ContDiffAt ℝ ∞ Ring.inverse (1-volterra L) :=
      inverse_smooth (R := C(I,H) →L[ℝ] C(I,H)) (volterra_unit L)
    exact hf.comp L (contDiff_const.sub hv).contDiffAt
  exact hi.clm_apply contDiff_const

lemma solve_iff (h : H) (L : C(I,H →L[ℝ] H)) (u : C(I,H)) :
    u = solve h L ↔ u = ContinuousMap.const I h + volterra L u := by
  have hm : (1-volterra L) u = u - volterra L u := rfl
  rw [← sub_eq_iff_eq_add,← hm]
  constructor
  · intro he
    rw [he,solve,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (volterra_unit L)]
    rfl
  · intro he
    rw [solve,← he,← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel _ (volterra_unit L)]
    rfl

end ColdSheet.Three.Approx
