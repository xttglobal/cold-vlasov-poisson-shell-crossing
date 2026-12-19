/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # A bounded frame for Newton's equation
In coordinates (x−tv,v) the field of a bounded Lipschitz acceleration is
bounded and Lipschitz on every finite time interval. Picard–Lindelöf thus
gives the full interval directly. -/
noncomputable section
open Set
open scoped NNReal
namespace ColdSheet.Three.Sheet

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma frame_norm {t T : ℝ} (ht : t ∈ Icc 0 T) (x : H) :
    ‖((-t) • x,x)‖ ≤ (1+T) * ‖x‖ := by
  rw [Prod.norm_def,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg ht.1]
  refine max_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (le_mul_of_one_le_left
    (norm_nonneg _) (le_add_of_nonneg_right (ht.1.trans ht.2)))
  exact ht.2.trans (le_add_of_nonneg_left zero_le_one)

private lemma pos_norm {t T : ℝ} (ht : t ∈ Icc 0 T) (z : H × H) :
    ‖z.1 + t • z.2‖ ≤ (1+T) * ‖z‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,add_mul,one_mul,Prod.norm_def]
  exact add_le_add (le_max_left _ _)
    (mul_le_mul ht.2 (le_max_right _ _) (norm_nonneg _) (ht.1.trans ht.2))

theorem newton_exists [CompleteSpace H] {A : H → H} {B L T : ℝ} (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : ∀ x, ‖A x‖ ≤ B)
    (hl : ∀ x y, ‖A x - A y‖ ≤ L * ‖x-y‖) (x₀ v₀ : H) :
    ∃ x v : ℝ → H, x 0 = x₀ ∧ v 0 = v₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x (v t) (Icc 0 T) t ∧ HasDerivWithinAt v (A (x t)) (Icc 0 T) t := by
  let G := fun (t : ℝ) (z : H × H) =>
    ((-t) • A (z.1 + t • z.2), A (z.1 + t • z.2))
  let d : ℝ≥0 := ⟨(1+T)*B, by positivity⟩
  let k : ℝ≥0 := ⟨(1+T)*(L*(1+T)), by positivity⟩
  have hA : LipschitzWith (⟨L,hL⟩ : ℝ≥0) A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  have hp : IsPicardLindelof G (⟨0,left_mem_Icc.mpr hT⟩ : Icc 0 T)
      (x₀,v₀) (d * T.toNNReal) 0 d k := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z _ w _
      rw [dist_eq_norm,dist_eq_norm]
      change ‖(((-t) • A (z.1 + t • z.2) - (-t) • A (w.1 + t • w.2)),
        A (z.1 + t • z.2) - A (w.1 + t • w.2))‖ ≤ ((1+T)*(L*(1+T))) * ‖z-w‖
      rw [← smul_sub,mul_assoc,mul_assoc]
      refine (frame_norm ht _).trans (mul_le_mul_of_nonneg_left ((hl _ _).trans
        (mul_le_mul_of_nonneg_left ?_ hL)) (by positivity))
      rw [add_sub_add_comm,← smul_sub]
      exact pos_norm ht (z-w)
    · intro z _
      have := hA.continuous
      unfold G
      fun_prop
    · intro t ht z _
      exact (frame_norm ht _).trans (mul_le_mul_of_nonneg_left (hb _) (by positivity))
    · simp [max_eq_left hT, Real.coe_toNNReal T hT]
  obtain ⟨α,hinit,hder⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change α 0 = (x₀,v₀) at hinit
  refine ⟨fun t => (α t).1 + t • (α t).2, fun t => (α t).2, by simp [hinit],
    by simp [hinit], fun t ht => ?_⟩
  have h₁ : HasDerivWithinAt (fun s => (α s).1) ((-t) • A ((α t).1 + t • (α t).2))
      (Icc 0 T) t :=
    (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)
  have h₂ : HasDerivWithinAt (fun s => (α s).2) (A ((α t).1 + t • (α t).2))
      (Icc 0 T) t :=
    (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)
  refine ⟨?_,h₂⟩
  simpa only [neg_smul,one_smul,neg_add_cancel_left] using
    h₁.fun_add ((hasDerivAt_id' t).hasDerivWithinAt.fun_smul h₂)

end ColdSheet.Three.Sheet
