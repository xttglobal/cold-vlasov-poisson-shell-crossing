/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WavePrefix

/-! A polynomial Hölder cost suffices in the logarithmic estimate. Bound
the Jacobian from below by 1/l only here, away from the stability estimate. -/
noncomputable section
open Set Real Filter ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

lemma rough_force_cost {B C L : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hC : 0 < C) (hc : C ≤ exp L) :
    C * exp (B*L) * log (exp (B*L)) * (1+|log (exp (-L))|) *
        exp (-L)^(-1-(1/2:ℝ)) ≤ exp ((4+2*B)*L) := by
  have hb := zero_le_one.trans hB
  have hl := zero_le_one.trans hL
  rw [log_exp,log_exp,abs_neg,abs_of_nonneg hl,Real.rpow_def_of_pos (exp_pos _),log_exp]
  have h₁ : B*L ≤ exp (B*L) := by linarith only [add_one_le_exp (B*L)]
  have h₂ : 1+L ≤ exp L := by rw [add_comm]; exact add_one_le_exp _
  have h₃ : exp (-L * (-1-(1/2))) ≤ exp (2*L) := exp_le_exp.mpr (by linarith)
  refine (show _ ≤ exp L * exp (B*L) * exp (B*L) * exp L * exp (2*L) from ?_).trans_eq ?_
  · exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
      h₁ (by positivity) (by positivity)) h₂ (by positivity) (by positivity)) h₃
      (by positivity) (by positivity)
  simp only [← exp_add]
  congr 1
  ring

variable {Γ φ : Potential} {K : Field} {δ M U κ : ℝ}

theorem force_polynomial (hg : IsGreen Γ K) (hφ : Datum φ) (i : Fin 3) (hδ : 0 < δ)
    (hU : 0 < U) (hm : 0 < M) (hk : 0 < κ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ l : ℕ in atTop, ∀ {Y : Sheet} {t : ℝ},
      Classical K (wave φ i δ l) Y (Ico 0 t) → t ≤ U →
      (∀ s ∈ Ico 0 t, ∀ q, ‖A Y s q‖ ≤ M ∧ κ*(t-s) ≤ J Y s q ∧ 1/(l:ℝ) ≤ J Y s q) →
      ∀ s ∈ Ico 0 t, HolderBound (accelDeriv K Y s) (1/2) (exp (D*log l)) := by
  have hα : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨C,hC,hv⟩ := initial_wave_holder hφ i hδ
  obtain ⟨k,hk',hf⟩ := material_weight hg hm hk hα
  obtain ⟨B,hB,hw⟩ := weighted_bound hU hα hk'
  obtain ⟨P,hP,hforce⟩ := force_holder hg hm hα
  refine ⟨4+2*(B*2),by linarith,?_⟩
  filter_upwards [initial_log hU hC,eventually_datum hφ i δ,eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop P)] with l hl hdat hl' hp
  intro Y t hY ht hb s hs
  have hvel : HolderBound (DV Y 0) (1/2) (C*l) := by
    rw [DV,hY.1.1.2]; exact hv l hl' hdat _ hα.2.le
  have hlog : 1 ≤ 2*log l := one_le_mul_of_one_le_of_one_le one_le_two hl.1
  have hD := mul_nonneg hC.le (Nat.cast_nonneg l)
  have hini := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) hD).trans hl.2
  have hhold := hw hY.1 ht hD hlog hini hvel
    (hf hY (fun r hr q => ⟨(hb r hr q).1,(hb r hr q).2.1⟩)) s hs
  rw [← mul_assoc] at hhold
  have hB' : 1 ≤ B*2 := one_le_mul_of_one_le_of_one_le hB one_le_two
  have hH := exp_le_exp.mpr (one_le_mul_of_one_le_of_one_le hB' hl.1)
  have he : exp (log l) = (l:ℝ) := exp_log (by exact_mod_cast hl')
  have hd : exp (-log l) = 1/(l:ℝ) := by rw [exp_neg,he,one_div]
  have hbound (q) : ‖fderiv ℝ (Y.x s) q‖ ≤ M ∧ exp (-log l) ≤ jac (Y.x s) q := by
    rw [hd]; exact ⟨(hb s hs q).1,(hb s hs q).2.2⟩
  have hh := hforce _ _ hH (exp_pos _) _ (hY.1.2.1 _ hs).1
    (slice_smooth hY.1.2.2.1 hs) hbound hhold
  exact fun p q => (hh p q).trans (mul_le_mul_of_nonneg_right
    (rough_force_cost hB' hl.1 hP (hp.trans_eq he.symm)) (rpow_nonneg (td_nonneg p q) _))

end ColdSheet.Three.Density.Track
