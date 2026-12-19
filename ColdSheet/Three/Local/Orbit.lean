/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Translate
import ColdSheet.Three.Kernel.PeriodicBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The orbit of a smooth displacement is smooth in the Banach norm. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three.Local

variable {α : ℝ}

/-- The translated difference has a small Lipschitz constant because the
second derivative of the original field is Lipschitz. -/
theorem quotient_diff {g : E → Mat} (hα : α ∈ Ioo (0:ℝ) 1) (hp : Periodic3 g)
    (hg : ContDiff ℝ ∞ g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b p,
    ‖quotient α (fun x => g (x+a)-g (x+b)) p‖ ≤ M * ‖a-b‖ := by
  obtain ⟨A,hA,h₁⟩ := smooth_lip hp hg
  obtain ⟨B,hB,h₂⟩ := smooth_lip hp.derivative (hg.fderiv_right (by simp))
  refine ⟨max B (A+A), le_max_of_le_left hB, fun a b p => ?_⟩
  let z := fun x => g (x+a)-g (x+b)
  have hd (x : E) : HasFDerivAt z (fderiv ℝ g (x+a)-fderiv ℝ g (x+b)) x :=
    ((hasFDerivAt_comp_add_right a).mpr ((hg.differentiable (by simp) _).hasFDerivAt)).sub
      ((hasFDerivAt_comp_add_right b).mpr ((hg.differentiable (by simp) _).hasFDerivAt))
  have hb (x : E) : ‖fderiv ℝ z x‖ ≤ B * ‖a-b‖ := by
    rw [(hd x).fderiv]
    simpa only [add_sub_add_left_eq_sub] using h₂ (x+a) (x+b)
  have hv (x : E) : ‖z x‖ ≤ A * ‖a-b‖ := by
    simpa only [add_sub_add_left_eq_sub] using h₁ (x+a) (x+b)
  change ‖quotient α z p‖ ≤ _
  rw [quotient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),max_mul_of_nonneg _ _
    (norm_nonneg _)]
  rcases le_total ‖p.x-p.y‖ 1 with h|h
  · apply le_trans _ (le_max_left _ _)
    have hh := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hd x).differentiableAt) (fun x _ => hb x) (mem_univ p.y) (mem_univ p.x)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [mul_left_comm,← div_eq_inv_mul]
    apply mul_le_of_le_one_right (by positivity)
    exact div_le_one_of_le₀ (Real.self_le_rpow_of_le_one (norm_nonneg _) h hα.2.le)
      (by positivity)
  · apply le_trans _ (le_max_right _ _)
    rw [add_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((norm_sub_le _ _).trans (add_le_add (hv _) (hv _)))
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h hα.1.le)

theorem orbit_continuous (hα : α ∈ Ioo (0:ℝ) 1) {u : Jet α} (hs : ContDiff ℝ ∞ (val u)) :
    Continuous (fun a => translate a u) := by
  have he : grad u = fderiv ℝ (val u) := funext fun p => (val_deriv u p).fderiv.symm
  have hg : ContDiff ℝ ∞ (grad u) := he.symm ▸ hs.fderiv_right (by simp)
  have hp : Periodic3 (grad u) := by rw [he]; exact (val_periodic u).derivative
  obtain ⟨A,hA,h₁⟩ := smooth_lip (val_periodic u) hs
  obtain ⟨B,hB,h₂⟩ := smooth_lip hp hg
  obtain ⟨C,hC,h₃⟩ := quotient_diff hα hp hg
  let M := max (max A B) C
  have hm : 0 ≤ M := hC.trans (le_max_right _ _)
  suffices LipschitzWith ⟨M,hm⟩ (fun a => translate a u) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm,dist_eq_norm]
  change ‖translate a u - translate b u‖ ≤ M * ‖a-b‖
  refine norm_le (by positivity) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · change ‖val u (p+a)-val u (p+b)‖ ≤ _
    refine (h₁ _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)
  · change ‖grad u (p+a)-grad u (p+b)‖ ≤ _
    refine (h₂ _ _).trans ?_
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _)
  · exact (h₃ a b p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end ColdSheet.Three.Local
