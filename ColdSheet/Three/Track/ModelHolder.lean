/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Oscillation
import ColdSheet.Three.Track.Polynomial

noncomputable section
open Set Real Filter ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ φ : Potential} {K : Field} {δ M U κ : ℝ} {i : Fin 3} {l : ℕ}

lemma waveCos_lip (i : Fin 3) (l : ℕ) (p q : E) :
    |waveCos i l p - waveCos i l q| ≤ freq l * td p q := by
  obtain ⟨x,hx,hx'⟩ := Geometry.nearest p q
  obtain ⟨k,hk⟩ := phase_translate i l hx
  have hf : 0 ≤ freq l := mul_nonneg (Nat.cast_nonneg l) two_pi_pos.le
  have he := abs_cos_sub_cos_le (freq l * x i) (freq l * q i)
  rw [← mul_sub,abs_mul,abs_of_nonneg hf] at he
  have hh : |x i - q i| ≤ td p q := (PiLp.norm_apply_le (x-q) i).trans_eq hx'
  rw [hk,cos_add_int_mul_two_pi] at he
  exact he.trans (mul_le_mul_of_nonneg_left hh hf)

lemma model_holder {F : E → Mat} {W : Field} (hM : 0 < M) (hl : 0 < l)
    (hf : ∀ p q, ‖F p - F q‖ ≤ M * td p q)
    (hw : ∀ p q, ‖W p - W q‖ ≤ M * td p q) (hb : ∀ p, ‖W p‖ ≤ M) :
    HolderBound (model i l F W) (1/2) ((2+2*π)*M*l) := by
  intro p q
  have hp := abs_cos_le_one (freq l * p i)
  have hq := waveCos_lip i l p q
  have hf' : 0 ≤ freq l := mul_nonneg (Nat.cast_nonneg l) two_pi_pos.le
  have he : model i l F W p - model i l F W q =
      perturb i 1 (F p-F q) (waveCos i l p • W p - waveCos i l q • W q) := by
    unfold model perturb
    rw [one_smul]
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      smul_sub,smul_comm (EuclideanSpace.proj i v)]
    abel
  rw [he]
  refine (perturb_norm (by norm_num) _ _).trans ?_
  have h₁ : ‖waveCos i l p • W p - waveCos i l q • W q‖ ≤
      M * td p q + freq l * td p q * M := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (waveCos i l p • W q) _).trans ?_
    rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (hw _ _))
      (mul_le_mul hq (hb _) (norm_nonneg _) (mul_nonneg hf' (td_nonneg _ _)))
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have htd := td_nonneg p q
  refine (add_le_add (hf _ _) h₁).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one htd (td_le_one _ _) (by norm_num : (1/2:ℝ) ≤ 1))
    (show 0 ≤ (2+2*π)*M*l by positivity))
  unfold freq
  linarith only [mul_le_mul_of_nonneg_right hl' (mul_nonneg hM.le htd)]

lemma holder_difference {D L : ℝ} {A B : E → Mat}
    (hD : 1 ≤ D) (hL : 1 ≤ L)
    (ha : HolderBound A (1/2) (exp (D*L))) (hb : HolderBound B (1/2) (exp (2*L))) :
    HolderBound (A-B) (1/2) (exp ((D+3)*L)) := by
  intro p q
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (ha p q) (hb p q)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg _ _) _)
  have hd := one_le_mul_of_one_le_of_one_le hD hL
  have h₁ := exp_le_exp.mpr (show D*L ≤ (D+2)*L by linarith)
  have h₂ := exp_le_exp.mpr (show 2*L ≤ (D+2)*L by linarith)
  have he : 2 ≤ exp L := by linarith [add_one_le_exp L]
  rw [show (D+3)*L = L+(D+2)*L by ring,exp_add]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right he (exp_pos ((D+2)*L)).le]

end ColdSheet.Three.Density.Track
