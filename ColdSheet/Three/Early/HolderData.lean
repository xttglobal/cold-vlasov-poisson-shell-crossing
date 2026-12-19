/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.ConsistencyUniform
import ColdSheet.Three.Geometry.EarlyCount

/-! # Uniform derivative and inverse bounds on compact classical intervals -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Early
open Geometry
variable {φ : Potential} {K : Field} {X : Sheet} {τ S : ℝ}

theorem compact_classical (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) :
    ∃ M k : ℝ, 0 < M ∧ k ∈ Ioc (0:ℝ) 1 ∧ ∀ t ∈ Icc 0 S,
      (∀ q, ‖A X t q‖ ≤ M) ∧ ∀ p q, 2*k*td p q ≤ td (X.x t p) (X.x t q) := by
  obtain ⟨M,hM,hm⟩ := compact_bound hc.1.continuous_A
    (fun t ht => lift_deriv (hc.1.2.1 t ht).1) hS
  obtain ⟨D,hD,hd⟩ := uniform_inverse hc hS
  let k := min 1 (D⁻¹/2)
  have hk : k ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min one_pos (half_pos (inv_pos.mpr hD)),min_le_left _ _⟩
  refine ⟨M,k,hM,hk,fun t ht => ⟨hm t ht,?_⟩⟩
  have hk' : 2*k ≤ D⁻¹ := by linarith only [show k ≤ D⁻¹/2 from min_le_right _ _]
  apply lift_lower_td (hc.1.2.1 t (Icc_subset_Ico_right hS ht)).1 (mul_nonneg (by norm_num) hk.1.le)
  exact fun p q => (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)).trans
    ((inv_mul_le_iff₀ hD).mpr (hd t ht p q))

lemma classical_slopes (hc : Classical K φ X (Ico 0 τ)) (hS : S < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ p q,
      ‖A X t p - A X t q‖ ≤ C * td p q ∧ ‖DV X t p - DV X t q‖ ≤ C * td p q := by
  obtain ⟨A₀,hA₀,hA⟩ := Sheet.smooth_periodic_bound (Sheet.smooth_A hc.1)
    (fun t ht => lift_deriv (hc.1.2.1 t ht).1) hS
  have hdv : ContDiffOn ℝ ∞ (Function.uncurry (DV X)) (Ico 0 τ ×ˢ univ) :=
    Sheet.smooth_label hc.1.2.2.2.1
  obtain ⟨B,hB,hb⟩ := Sheet.smooth_periodic_bound hdv
    (fun t ht => periodic_deriv (hc.1.2.1 t ht).2.1) hS
  refine ⟨max A₀ B,hA₀.trans (le_max_left _ _),fun t ht p q => ?_⟩
  have h₁ := hA t ht t ht p q
  have h₂ := hb t ht t ht p q
  rw [sub_self,abs_zero,zero_add] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (td_nonneg _ _)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (td_nonneg _ _))⟩

end ColdSheet.Three.Early
