/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.DensityHolder

/-! # Pulling the Eulerian Hölder estimate back to the labels -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.BeforeTime
variable {Y K : Field} {Γ : Potential} {M j H α B C D L : ℝ}

/-- Cost of the Hölder seminorm of the pushed-forward density per unit
of Hölder seminorm of the deformation. -/
def densityCost (C D M j α : ℝ) := C*M^2/j^2 * (D*M^2/j)^α

lemma densityCost_pos (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hj : 0 < j) (α : ℝ) :
    0 < densityCost C D M j α := by unfold densityCost; positivity

private lemma pull_holder {g : Field} {U A : ℝ}
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M)
    (hM : 0 < M) (hα : 0 ≤ α) (hH : 0 ≤ H) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hh : HolderBound (fderiv ℝ Y) α H)
    (hg : Differentiable ℝ g) (hs : ∀ x, ‖fderiv ℝ g x‖ ≤ U)
    (ha : HolderBound (fderiv ℝ g) α (A*H)) :
    HolderBound (fderiv ℝ (g ∘ Y)) α ((U+A*M^α*M)*H) ∧
    ∀ q, ‖fderiv ℝ (g ∘ Y) q‖ ≤ U*M := by
  have he (q) := fderiv_comp q (hg (Y q)) (hc.differentiable (by simp) q)
  have htd := Geometry.lift_td_lip hy (C := M) (fun p q =>
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiable (by simp) x) (fun x _ => hm x) (mem_univ q) (mem_univ p))
  refine ⟨?_,fun q => ?_⟩
  · intro p q
    rw [he,he]
    have hsplit (a b u v : Mat) :
        a.comp u - b.comp v = a.comp (u-v) + (a-b).comp v := by
      ext x
      simp
    rw [hsplit]
    have hd := rpow_le_rpow (td_nonneg _ _) (htd p q) hα
    rw [mul_rpow hM.le (td_nonneg _ _)] at hd
    have hh' := (ha (Y p) (Y q)).trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hA hH))
    refine (norm_add_le _ _).trans ((add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hs _) (hh p q) (norm_nonneg _) hU))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hh' (hm q) (norm_nonneg _) ((norm_nonneg _).trans hh')))).trans_eq ?_)
    ring
  · rw [he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hs _) (hm _) (norm_nonneg _) hU)

theorem pull_tidal (hg : IsGreen Γ K) (hα : 0 ≤ α)
    (hB : 0 < B)
    (hest : ∀ r : Potential, Periodic3 r → ContDiff ℝ ∞ r → ∀ R D L : ℝ,
      0 ≤ R → 0 ≤ D → 0 ≤ L → (∀ z, ‖r z‖ ≤ R) → HolderBound r α D → D ≤ R * exp L →
      HolderBound (fderiv ℝ (convolution K r)) α (B*D) ∧
      ∀ x, ‖fderiv ℝ (convolution K r) x‖ ≤ B*R*(1+L))
    (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hj : 0 < j) (hH : 0 ≤ H)
    (hd : ∀ L : Mat, ‖L‖ ≤ M → ∀ v, Geometry.jac L * ‖v‖ ≤ D*M^2*‖L v‖)
    (hjc : ∀ L R : Mat, ‖L‖ ≤ M → ‖R‖ ≤ M →
      |Geometry.jac L - Geometry.jac R| ≤ C*M^2*‖L-R‖)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M)
    (hdet : ∀ q, j ≤ jac Y q) (hh : HolderBound (fderiv ℝ Y) α H)
    (hL : 0 ≤ L) (hlog : densityCost C D M j α * H ≤ j⁻¹ * exp L) :
    HolderBound (fderiv ℝ (F K Y)) α
      ((B*j⁻¹*(1+L)+B*densityCost C D M j α*M^α*M)*H) ∧
    ∀ q, ‖fderiv ℝ (F K Y) q‖ ≤ B*j⁻¹*(1+L)*M := by
  have hp (q) := hj.trans_le (hdet q)
  have hb := hy.bijective hc hp
  have hr := hy.rho_periodic hb
  have hs := rho_smooth hc hp hb
  have hd' := rho_holder hy hc hb hC hD hM hj hH hα hm hdet hd hjc hh
  have hrho (z) : ‖rho Y z‖ ≤ j⁻¹ := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact inv_anti₀ hj (hdet _)
  have hcost := densityCost_pos hC hD hM hj α
  obtain ⟨h₁,h₂⟩ := hest _ hr hs _ _ _ (inv_pos.mpr hj).le
    (mul_nonneg hcost.le hH) hL hrho hd' hlog
  rw [force_convolution hg hy hc hp hb]
  rw [← mul_assoc B] at h₁
  exact pull_holder hy hc hm hM hα hH (mul_pos hB hcost).le (by positivity) hh
    (fun x => (convolution_hasFDeriv hg hr hs x).differentiableAt) h₂ h₁

end ColdSheet.Three.BeforeTime
