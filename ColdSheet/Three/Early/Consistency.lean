/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.ConsistencyAverage
import ColdSheet.Three.Early.ConsistencyUniform

/-! # Uniform C¹ consistency of the softened force on compact classical intervals -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff
namespace ColdSheet.Three.Early

theorem reference_consistency {Γ K χ φ X τ S} (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc 0 S, ∀ q,
      ‖F (softened K χ ε) (X.x t) q - F K (X.x t) q‖ ≤ M*ε ∧
      ‖fderiv ℝ (F (softened K χ ε) (X.x t)) q - fderiv ℝ (F K (X.x t)) q‖ ≤ M*ε := by
  obtain ⟨M,hM,hm⟩ := uniform_force hg hc hS
  refine ⟨M + M*M,by positivity,fun ε he t ht q => ?_⟩
  obtain ⟨hA,hb,hL⟩ := hm t ht
  have ht' := Icc_subset_Ico_right hS ht
  have hl := (hc.1.2.1 t ht').1
  have hs := slice_smooth hc.1.2.2.1 ht'
  have hj := hc.2 t ht'
  have hbij := hl.bijective hs hj
  let W := convolution K (rho (X.x t))
  have hp : Periodic3 W := convolution_periodic (hl.rho_periodic hbij)
  have hd : Differentiable ℝ W := fun x =>
    (convolution_hasFDeriv hg (hl.rho_periodic hbij) (rho_smooth hs hj hbij) x).differentiableAt
  have hd' : Continuous (fderiv ℝ W) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M,hM.le⟩) ?_).continuous
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hL x y
  have hw (x y) : ‖W x - W y‖ ≤ M * ‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hd p) (fun p _ => hb p) (mem_univ y) (mem_univ x)
  rw [force_average hg hχ he.1 hl hs hj,force_convolution hg hl hs hj hbij]
  constructor
  · exact (avg_error hχ he.1 hM.le hd.continuous hw (X.x t q)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) he.1.le)
  have hav := avg_derivative hχ hp hd hd' hb ε (X.x t q)
  have hq := hs.differentiable (by simp) q
  rw [fderiv_comp q hav.differentiableAt hq, fderiv_comp q (hd _) hq, hav.fderiv]
  let D := (∫ z, χ z • fderiv ℝ W (X.x t q-ε • z))
  change ‖D * A X t q - fderiv ℝ W (X.x t q) * A X t q‖ ≤ _
  rw [← sub_mul]
  have he' := avg_error hχ he.1 hM.le hd' hL (X.x t q)
  refine (norm_mul_le _ _).trans ((mul_le_mul he' (hA q) (norm_nonneg _)
    (mul_nonneg hM.le he.1.le)).trans ?_)
  rw [mul_right_comm,add_mul]
  exact le_add_of_nonneg_left (mul_nonneg hM.le he.1.le)

end ColdSheet.Three.Early
