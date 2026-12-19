/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WeightedBarrier
import ColdSheet.Three.Density.ForceHolder

/-! # Uniform spatial regularity before crossing -/
noncomputable section
open Set Real ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Density
variable {Γ φ : Potential} {K : Field} {X : Sheet} {M c T U α : ℝ}

lemma log_product {τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    1 + |log (c*τ)| ≤ (1+|log c|)*(1+|log τ|) := by
  rw [log_mul hc.ne' hτ.ne']
  linarith only [abs_add_le (log c) (log τ),mul_nonneg (abs_nonneg (log c)) (abs_nonneg (log τ))]

theorem material_weight (hg : IsGreen Γ K) (hM : 0 < M) (hc : 0 < c)
    (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ {φ : Potential} {X : Sheet} {T : ℝ},
      Classical K φ X (Ico 0 T) →
      (∀ s ∈ Ico 0 T, ∀ q, ‖A X s q‖ ≤ M ∧ c*(T-s) ≤ J X s q) →
      ∀ s ∈ Ico 0 T, ∀ H : ℝ, exp 1 ≤ H → HolderBound (A X s) α H →
        HolderBound (accelDeriv K X s) α (k * H * log H * (1+|log (T-s)|) * (T-s)^(-1-α)) := by
  obtain ⟨C,hC,hf⟩ := force_holder hg hM hα
  refine ⟨C * (1 + |log c|) * c^(-1-α),by positivity,?_⟩
  intro φ X T hX hb s hs H hH hh p q
  have hτ := sub_pos.mpr hs.2
  have hu := hf H _ hH (mul_pos hc hτ) _ (hX.1.2.1 _ hs).1
    (slice_smooth hX.1.2.2.1 hs) (hb s hs) hh
  have hp := (exp_pos _).trans_le hH
  have hl := zero_le_one.trans (show 1 ≤ log H by simpa only [log_exp] using log_le_log (exp_pos _) hH)
  refine (hu p q).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg p q) α))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_product hc hτ)
    (show 0 ≤ C*H*log H by positivity)) (rpow_nonneg (mul_pos hc hτ).le (-1-α))).trans_eq ?_
  rw [mul_rpow hc.le hτ.le]
  ring

theorem uniform_holder (hg : IsGreen Γ K) (hX : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hα : α ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hc : 0 < c)
    (hb : ∀ s ∈ Ico 0 T, ∀ q, ‖A X s q‖ ≤ M ∧ c*(T-s) ≤ J X s q) :
    ∃ B : ℝ, exp 1 ≤ B ∧ ∀ s ∈ Ico 0 T, HolderBound (A X s) α B := by
  obtain ⟨k,hk,hf⟩ := material_weight hg hm hc hα
  exact deformation_holder_weighted hX.1 hT hα hk (hf hX hb)

end ColdSheet.Three.Density
