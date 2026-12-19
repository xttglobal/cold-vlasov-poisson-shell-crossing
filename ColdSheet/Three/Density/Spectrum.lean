/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Matrix

/-! # Rank stability in dimension three

A two-dimensional space contains a nonzero vector killed by any one
functional. Apply this to the two least expanded Gram eigenvectors.
In particular, an arbitrarily large perturbation in one column is harmless
if the other two columns stay close to those of an invertible map. -/
noncomputable section
open scoped RealInnerProductSpace
namespace ColdSheet.Three.Density

private lemma two_scalars (x y : ℝ) :
    ∃ a b : ℝ, 0 < a^2+b^2 ∧ a*x+b*y=0 := by
  by_cases hx : x = 0
  · exact ⟨1,0,by norm_num,by simp [hx]⟩
  · exact ⟨y,-x,add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr hx)),
      by ring⟩

private lemma gram_combination (L : Mat) (n : Module.finrank ℝ E = 3) (i j : Fin 3)
    (h : i ≠ j) (a b : ℝ) :
    let v := L.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis n
    ‖a • v i + b • v j‖ ^ 2 = a^2 + b^2 ∧
    ‖L (a • v i + b • v j)‖ ^ 2 =
      a^2 * L.toLinearMap.singularValues i.val ^ 2 +
      b^2 * L.toLinearMap.singularValues j.val ^ 2 := by
  intro v
  have hoc : ⟪v i, v j⟫ = 0 := v.inner_eq_zero h
  have ho : ⟪L (v i), L (v j)⟫ = 0 := by
    exact (gram_pair L.toLinearMap n i j).trans (by rw [show ⟪v i, v j⟫ = 0 from hoc, mul_zero])
  have hs (k : Fin 3) : ‖L (v k)‖ ^ 2 = L.toLinearMap.singularValues k.val ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (gram_pair L.toLinearMap n k k).trans (by rw [v.inner_eq_one, mul_one])
  constructor
  · rw [norm_sq_plane _ _ hoc, v.norm_eq_one, v.norm_eq_one, one_pow, mul_one, mul_one]
  · rw [map_add, map_smul, map_smul, norm_sq_plane _ _ ho, hs, hs]

theorem low_direction (L : Mat) (f : E →ₗ[ℝ] ℝ) :
    ∃ u : E, u ≠ 0 ∧ f u = 0 ∧ ‖L u‖ ≤ σ₂ L * ‖u‖ := by
  let n : Module.finrank ℝ E = 3 := by simp [E]
  let v := L.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis n
  obtain ⟨a,b,hp,he⟩ := two_scalars (f (v 1)) (f (v 2))
  obtain ⟨hn,hm⟩ := gram_combination L n 1 2 (by decide) a b
  refine ⟨a • v 1 + b • v 2, ?_, ?_, ?_⟩
  · intro h
    have hz : ‖a • v 1 + b • v 2‖ ^ 2 = 0 := by rw [h, norm_zero, zero_pow (by decide)]
    exact hp.ne (hz.symm.trans hn)
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact he
  · have hs : L.toLinearMap.singularValues 2 ≤ σ₂ L :=
      L.toLinearMap.singularValues_antitone (show 1 ≤ 2 by decide)
    apply le_of_sq_le_sq _ (mul_nonneg (L.toLinearMap.singularValues_nonneg 1) (norm_nonneg _))
    rw [hm, mul_pow, hn, mul_comm _ (a^2 + b^2), add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (L.toLinearMap.singularValues_nonneg _) hs 2) (sq_nonneg b))

theorem high_plane (L : Mat) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ u : E, f u = 0 → σ₂ L * ‖u‖ ≤ ‖L u‖ := by
  let n : Module.finrank ℝ E = 3 := by simp [E]
  let v := L.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis n
  refine ⟨(innerSL ℝ (v 2)).toLinearMap, ?_⟩
  intro u hu
  change ⟪v 2, u⟫ = 0 at hu
  have he := v.sum_repr' u
  rw [Fin.sum_univ_three, hu, zero_smul, add_zero] at he
  obtain ⟨hn,hm⟩ := gram_combination L n 0 1 (by decide) ⟪v 0, u⟫ ⟪v 1, u⟫
  have hs : σ₂ L ≤ L.toLinearMap.singularValues 0 :=
    L.toLinearMap.singularValues_antitone (Nat.zero_le 1)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← he, hm, mul_pow, hn, mul_comm (σ₂ L ^ 2), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (L.toLinearMap.singularValues_nonneg 1) hs 2) (sq_nonneg _)) le_rfl

theorem sigma_plane (L R : Mat) (f : E →ₗ[ℝ] ℝ) {c e : ℝ}
    (hr : ∀ u, f u = 0 → c * ‖u‖ ≤ ‖R u‖)
    (he : ∀ u, f u = 0 → ‖R u - L u‖ ≤ e * ‖u‖) : c - e ≤ σ₂ L := by
  obtain ⟨u,hu,hf,hl⟩ := low_direction L f
  have hn : ‖R u‖ - ‖L u‖ ≤ e * ‖u‖ := (norm_sub_norm_le _ _).trans (he u hf)
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp
  rw [sub_mul]
  linarith only [hr u hf, hn, hl]

/-- One-sided Weyl estimate, sufficient for persistence of the rank margin. -/
theorem sigma_sub_norm (L R : Mat) : σ₂ R - ‖R-L‖ ≤ σ₂ L := by
  obtain ⟨f,hf⟩ := high_plane R
  exact sigma_plane L R f hf fun u _ => (R-L).le_opNorm u

theorem sigma_lipschitz (L R : Mat) : |σ₂ R - σ₂ L| ≤ ‖R-L‖ := by
  have h := sigma_sub_norm L R
  have h' := sigma_sub_norm R L
  rw [norm_sub_rev] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ColdSheet.Three.Density
