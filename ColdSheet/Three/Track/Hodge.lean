/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Operator
import ColdSheet.Three.Local.Translate
import ColdSheet.Three.Density.TidalHolder

/-! # Div-curl estimate after composition with a lift

Use the Hodge identity only for increments. This leaves the mean arbitrary
and measures the Hölder seminorm on the label side of the change of variables. -/
noncomputable section
open MeasureTheory Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

def dc (A : Matrix3) (i j : Fin 3) : ℝ :=
  (if i = j then A.trace else 0) + (A i j - A j i)

variable {Γ : Potential} {K g Y : Field} {C R L H M : ℝ}
open Local in
lemma read_dc {α : ℝ} (ha : 0 < α) (u : Jet α) (i j : Fin 3) (x : E) :
    read (divCurl (deformation ha u) i j) x = dc (coords (fderiv ℝ (val u) x)) i j := by
  have hadd (a b : Scalar α) : read (a+b) x = read a x + read b x := rfl
  have hsub (a b : Scalar α) : read (a-b) x = read a x - read b x := rfl
  have hzero : read (0 : Scalar α) x = 0 := rfl
  rw [(val_deriv u x).fderiv]
  by_cases h : i = j <;> simp only [h,dc,divCurl,deformation,if_true,if_false,hadd,hsub,
    hzero,read_sum,read_entry,Matrix.trace,Matrix.diag_apply]

open Local in
lemma component_bound (hg : IsGreen Γ K) (hp : Periodic3 g) (hc : ContDiff ℝ ∞ g)
    (hR : ∀ x i j, ‖dc (coords (fderiv ℝ g x)) i j‖ ≤ R)
    (x h : E) (i : Fin 3) :
    ‖(g (x+h)-g x) i‖ ≤ 3 * (R * (∫ z, ‖K (z+h)-K z‖ ∂dq)) := by
  let m := ∫ x, g x ∂dq
  let f := fun x => g x - m
  have hf : Periodic3 f := fun a b he => congrArg (· - m) (hp _ _ he)
  have hs : ContDiff ℝ ∞ f := hc.sub contDiff_const
  have h0 : (∫ x, f x ∂dq) = 0 := by
    rw [show f = fun x => g x - m from rfl,
      integral_sub (integrable_dq_cont hc.continuous) (integrable_const _)]
    simp [m]
  have ha : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨u,hu⟩ := mem_jet ha hf hs
  obtain ⟨B,hB⟩ := inverse_exists hg ha
  let N := divCurl (deformation ha.1 u)
  have hsum (y : E) : (∑ j, val (B i j (N i j)) y) = -f y i • axes i := by
    rw [← show val u y = f y from congrFun hu y]
    exact row_sum hg hB ha.1 u (by rwa [hu]) (by rwa [hu]) y i
  have hbound (j : Fin 3) (y : E) : ‖read (N i j) y‖ ≤ R := by
    unfold N
    rw [read_dc,hu,show fderiv ℝ f y = fderiv ℝ g y from fderiv_sub_const m]
    exact hR y i j
  have he : ‖(g (x+h)-g x) i‖ = ‖(∑ j, val (B i j (N i j)) (x+h)) -
      ∑ j, val (B i j (N i j)) x‖ := by
    rw [hsum,hsum,← sub_smul,norm_smul,axes.norm_eq_one,mul_one,neg_sub_neg,
      ← PiLp.sub_apply,show f x-f (x+h) = g x - g (x+h) from sub_sub_sub_cancel_right _ _ _,
      PiLp.sub_apply,PiLp.sub_apply,norm_sub_rev]
  rw [he,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hb (j : Fin 3) : ‖val (B i j (N i j)) (x+h)-val (B i j (N i j)) x‖ ≤
      R * ∫ z, ‖K (z+h)-K z‖ ∂dq := by
    rw [hB,hB,← sub_smul,norm_smul,axes.norm_eq_one,mul_one,← PiLp.sub_apply]
    exact (PiLp.norm_apply_le _ _).trans
      (convolution_delta hg (read_periodic _) (read_cont _) (hbound j) x h)
  exact (Finset.sum_le_sum (fun j _ => hb j)).trans_eq (by simp)

theorem hodge_increment (hg : IsGreen Γ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Field, Periodic3 g → ContDiff ℝ ∞ g → ∀ R : ℝ, 0 ≤ R →
    (∀ x i j, ‖dc (coords (fderiv ℝ g x)) i j‖ ≤ R) →
    ∀ x h : E, ∀ n : ℕ, ‖g (x+h) - g x‖ ≤ C * R * (scale n + n * ‖h‖) := by
  obtain ⟨C,hC,hd⟩ := kernel_translation hg
  refine ⟨9*C,by positivity,?_⟩
  intro g hp hc R hR hu x h n
  let v := g (x+h)-g x
  let A := ∫ z, ‖K (z+h)-K z‖ ∂dq
  have hv : ∑ i, v i • axes i = v := axes.sum_repr _
  change ‖v‖ ≤ _
  conv_lhs => rw [← hv]
  refine (norm_sum_le _ _).trans ?_
  have hh (i : Fin 3) : ‖v i • axes i‖ ≤ 3 * (R * (C*(scale n + n*‖h‖))) := by
    rw [norm_smul,axes.norm_eq_one,mul_one]
    exact (component_bound hg hp hc hu x h i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hd h n) hR) (by norm_num))
  exact (Finset.sum_le_sum (fun j _ => hh j)).trans_eq (by simp; ring)

end ColdSheet.Three.Density.Track
