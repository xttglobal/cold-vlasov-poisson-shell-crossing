/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Embedding
import ColdSheet.Three.Density.Compact
import ColdSheet.Three.Density.Approximation
import Mathlib.Analysis.Calculus.MeanValue

/-! # Summability and the derivative bounds in the second-difference norm -/
noncomputable section
open Set Filter
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma second_le_lipschitz {g : Field} {M : ℝ} (hg : Differentiable ℝ g)
    (hL : ∀ x y, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ M * ‖y-x‖) (q h : E) :
    ‖secondDiff g q h‖ ≤ M * ‖h‖ ^ 2 := by
  let d : Field := fun p => g (p+h) - g p
  have hd (x : E) : HasFDerivAt d (fderiv ℝ g (x+h) - fderiv ℝ g x) x :=
    ((hasFDerivAt_comp_add_right h).mpr (hg _).hasFDerivAt).sub (hg x).hasFDerivAt
  have hb (x : E) : ‖fderiv ℝ d x‖ ≤ M * ‖h‖ := by
    rw [(hd x).fderiv]
    simpa only [add_sub_cancel_left] using hL x (x+h)
  have he : secondDiff g q h = d q - d (q-h) := by
    simp only [secondDiff, d, sub_add_cancel, two_smul]
    abel
  rw [he]
  have hle := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hd x).differentiableAt) (fun x _ => hb x) (mem_univ (q-h)) (mem_univ q)
  simpa only [sub_sub_cancel, pow_two, mul_assoc] using hle

theorem summable_smooth {g : Field} (hg : ContDiff ℝ ∞ g)
    (hp : Periodic3 (fderiv ℝ g)) :
    Summable fun j : ℕ => modulus g (scale j) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨M,hM⟩ := hp.derivative.bounded (hD.continuous_fderiv (by simp))
  have hm := (norm_nonneg _).trans (hM 0)
  have hL (x y : E) : ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ M * ‖y-x‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hD.differentiable (by simp) z) (fun z _ => hM z) (mem_univ x) (mem_univ y)
  have hs : Summable scale := by unfold scale; simpa only [one_div] using summable_geometric_two
  refine Summable.of_nonneg_of_le (fun j => modulus_nonneg g (scale_pos j).le) ?_ (hs.mul_left M)
  intro j
  refine modulus_le g (scale_pos j) ?_
  intro q h hh
  exact ((second_le_lipschitz (hg.differentiable (by simp)) hL q h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hm)).trans_eq (by ring)

theorem summable_lift {Y : Field} (hY : Lift Y) (hc : ContDiff ℝ ∞ Y) :
    Summable fun j : ℕ => modulus Y (scale j) :=
  summable_smooth hc (lift_derivative hY)

theorem gradient_smooth {φ : Potential} (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (u₀ φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := h.fderiv_right (by simp)
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp hd

theorem gradient_periodic {φ : Potential} (h : Periodic3 φ) : Periodic3 (u₀ φ) := by
  intro x y he
  exact congrArg (InnerProductSpace.toDual ℝ E).symm (h.derivative x y he)

theorem norm_gradient_le {φ : Potential} (hp : Periodic3 φ) (hc : ContDiff ℝ ∞ φ)
    (q : E) : ‖u₀ φ q‖ ≤ bNorm φ := by
  obtain ⟨C,hC⟩ := (gradient_periodic hp).bounded (gradient_smooth hc).continuous
  have hb : BddAbove (range fun x => ‖u₀ φ x‖) := ⟨C,forall_mem_range.mpr hC⟩
  exact (le_ciSup hb q).trans (le_add_of_nonneg_right (seminorm_nonneg _))

theorem norm_hessian_le {φ : Potential} (hp : Periodic3 φ) (hc : ContDiff ℝ ∞ φ)
    (q : E) : ‖fderiv ℝ (u₀ φ) q‖ ≤ 3 * bNorm φ := by
  have h := gradient_periodic hp
  have h' := gradient_smooth hc
  obtain ⟨C,hC⟩ := h.bounded h'.continuous
  have hs := summable_smooth h' h.derivative
  exact (derivative_le_seminorm h hC hs q).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Real.iSup_nonneg fun _ => norm_nonneg _)) (by norm_num))

theorem bNorm_pos {φ : Potential} (hφ : Datum φ) : 0 < bNorm φ := by
  obtain ⟨x,y,hxy⟩ := hφ.2
  by_contra! h
  refine hxy (is_const_of_fderiv_eq_zero (hφ.1.2.1.differentiable (by simp)) ?_ x y)
  intro q
  have hz := norm_le_zero_iff.mp ((norm_gradient_le hφ.1.1 hφ.1.2.1 q).trans h)
  rw [← toDual_gradient]
  exact (congrArg (InnerProductSpace.toDual ℝ E) hz).trans (map_zero _)

theorem datum_open {φ : Potential} (hφ : Datum φ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ψ, SmoothMeanZero ψ → bNorm (ψ-φ) < r → Datum ψ := by
  have hn : Datum (-φ) := by
    obtain ⟨x,y,hxy⟩ := hφ.2
    refine ⟨⟨fun a b h => congrArg Neg.neg (hφ.1.1 a b h), hφ.1.2.1.neg, ?_⟩,
      x,y,fun he => hxy (neg_inj.mp he)⟩
    simp only [Pi.neg_apply, MeasureTheory.integral_neg, hφ.1.2.2, neg_zero]
  refine ⟨_,bNorm_pos hn,?_⟩
  intro ψ hs h
  refine ⟨hs,?_⟩
  by_contra hh
  rw [eq_zero_of_constant hs hh, zero_sub] at h
  exact lt_irrefl _ h

end ColdSheet.Three.Density
