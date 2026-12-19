/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SliceShell
import ColdSheet.Three.Geometry.KernelDiff
import ColdSheet.Three.Kernel.Bounds

/-! # Odd kernel cancellation at a pair of reflected points -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Early
open Limit Geometry
variable {Γ χ : Potential} {K : Field} {C β M k ε d δ a b : ℝ} {x y : E}

private lemma reflected_point
    (hk : 0 < k) (hC : 0 < C) (hM : 0 < M) (hβ : 0 < β)
    (hd : d ∈ Icc (0:ℝ) 1) (hδ : 0 < δ)
    (ha : ‖a‖ ≤ M) (hab : ‖a-b‖ ≤ M * d^β)
    (hK : ‖K y‖ ≤ C/(k*(δ+d))^2)
    (hpair : ‖K x - K y‖ ≤ C * min 1 ((δ+d*d^β)/(k*(δ+d))) / (k*(δ+d))^2) :
    ‖a • K x - b • K y‖ ≤
      (M*C/k^3 + M*C/k^2) * (δ+d*d^β) / (δ+d)^3 := by
  have hd' := hd.1
  have hr := add_pos_of_pos_of_nonneg hδ hd'
  have h₁ : ‖a • (K x - K y)‖ ≤ (M*C/k^3) * (δ+d*d^β) / (δ+d)^3 := by
    rw [norm_smul]
    refine (mul_le_mul ha hpair (norm_nonneg _) hM.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le) (sq_nonneg _)) hM.le).trans_eq ?_
    field_simp
  have h₂ : ‖(a-b) • K y‖ ≤ (M*C/k^2) * (δ+d*d^β) / (δ+d)^3 := by
    rw [norm_smul]
    have hpow := Real.rpow_le_one hd.1 hd.2 hβ.le
    have hp : d^β * (δ+d) ≤ δ+d*d^β := by
      rw [mul_add,mul_comm _ d]
      exact add_le_add (mul_le_of_le_one_left hδ.le hpow) le_rfl
    refine (mul_le_mul hab hK (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = (M*C/k^2) * (d^β * (δ+d)) / (δ+d)^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
        (by positivity)
  rw [show a • K x - b • K y = a • (K x - K y) + (a-b) • K y by
    rw [smul_sub,sub_smul]; abel,add_mul,add_div]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem reflected_kernel (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hk : 0 < k) (hM : 0 < M) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ δ : ℝ, 0 < δ →
      ∀ d ∈ Icc (0:ℝ) 1, ∀ (a b : ℝ) (x y : E),
      ‖a‖ ≤ M → ‖a-b‖ ≤ M * d^β →
      k*(δ+d) ≤ ε + td x 0 → k*(δ+d) ≤ ε + td y 0 →
      td x y ≤ M * (δ+d*d^β) →
      ‖a • softened K χ ε x + b • softened K χ ε (-y)‖ ≤
        C * (δ+d*d^β) / (δ+d)^3 := by
  obtain ⟨C,hC,h⟩ := kernel_diff hg.2.1 (softBounds hg hχ) hM.le
  refine ⟨M*C/k^3 + M*C/k^2,by positivity,fun ε he δ hδ d hd a b x y ha hab hx hy hxy => ?_⟩
  have hr := mul_pos hk (add_pos_of_pos_of_nonneg hδ hd.1)
  have hd' := hd.1
  rw [Kernel.softened_neg hg hχ,smul_neg,← sub_eq_add_neg]
  exact reflected_point hk hC hM hβ hd hδ ha hab (h ε he y _ hr hy).1
    ((h ε he x _ hr hx).2.2 y _ (by positivity) hy hxy).1

end ColdSheet.Three.Early
