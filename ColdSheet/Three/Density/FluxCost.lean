/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.TidalHolder
import ColdSheet.Three.Before.ForceHolder

/-! # The logarithmic cost of the Eulerian velocity derivative -/
noncomputable section
open Real Set ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {Γ : Potential} {Y K : Field} {M C D H l α : ℝ}

lemma log_cost (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hα : 0 < α)
    (hH : exp 1 ≤ H) (hl : 0 < l) :
    let b := 3 + α + |log (C*M^2*(D*M^2)^α)|
    let L := b * log H * (1+|log l|)
    1 ≤ L ∧ densityCost C D M l α * H ≤ l⁻¹ * exp L := by
  intro b L
  have hH' := (exp_pos _).trans_le hH
  have hx : 1 ≤ log H := by simpa only [log_exp] using log_le_log (exp_pos _) hH
  have hx' := zero_lt_one.trans_le hx
  let a := |log (C*M^2*(D*M^2)^α)|
  have ha : 0 ≤ a := abs_nonneg _
  have hL : 1 + a + (1+α)*|log l| + log H ≤ L := by
    have hq : 0 ≤ (1+a)*|log l| := by positivity
    change _ ≤ (3+α+a)*log H*(1+|log l|)
    have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1+α)*|log l|)
    have h₂ := mul_nonneg hx'.le hq
    have h₃ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2+α+a)
    linarith only [h₁,h₂,h₃,hα,abs_nonneg (log l),mul_nonneg hx'.le (abs_nonneg (log l))]
  refine ⟨le_trans ?_ hL,?_⟩
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right ha)
      (by positivity)) hx'.le
  rw [le_inv_mul_iff₀ hl,← log_le_iff_le_exp (mul_pos hl (mul_pos
    (densityCost_pos hC hD hM hl α) hH'))]
  have he : l * (densityCost C D M l α * H) =
      C*M^2*(D*M^2)^α * H / (l * l^α) := by
    rw [densityCost,div_rpow (by positivity) hl.le]
    field_simp
  rw [he,log_div (by positivity) (by positivity),log_mul (by positivity) hH'.ne',
    log_mul hl.ne' (by positivity),log_rpow hl]
  have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (log l)) (by positivity : 0 ≤ 1+α)
  have haux : log (C*M^2*(D*M^2)^α) ≤ a := le_abs_self _
  linarith only [haux,hneg,hL]

theorem tidal_cost (hg : IsGreen Γ K) (hM : 0 < M) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (H l : ℝ), exp 1 ≤ H → 0 < l → ∀ Y : Field, Lift Y →
      ContDiff ℝ ∞ Y → (∀ q, ‖fderiv ℝ Y q‖ ≤ M ∧ l ≤ jac Y q) →
      HolderBound (fderiv ℝ Y) α H → ∀ x,
      l⁻¹ + ‖fderiv ℝ (convolution K (rho Y)) x‖ ≤ B * l⁻¹ * log H * (1+|log l|) := by
  obtain ⟨B,hB,hest⟩ := tidal_holder hg hα
  obtain ⟨C,hC,hC'⟩ := det_quadratic
  obtain ⟨D,hD,hD'⟩ := min_quadratic
  let b := 3 + α + |log (C*M^2*(D*M^2)^α)|
  have ha := hα.1
  refine ⟨(1+2*B)*b,by unfold b; positivity,?_⟩
  intro H l hH hl Y hy hc hm hh x
  have hp (q) := hl.trans_le (hm q).2
  have hb := hy.bijective hc hp
  have hH' := (exp_pos _).trans_le hH
  let L := b * log H * (1+|log l|)
  have hu := log_cost hM hC hD ha hH hl
  have hρ (z) : ‖rho Y z‖ ≤ l⁻¹ := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact inv_anti₀ hl (hm _).2
  have hr := rho_holder hy hc hb hC hD hM hl hH'.le ha.le (fun q => (hm q).1)
    (fun q => (hm q).2) (hD' _ hM) (hC' _ hM) hh
  have h := (hest _ (hy.rho_periodic hb) (rho_smooth hc hp hb) _ _ L
    (inv_pos.mpr hl).le (mul_pos (densityCost_pos hC hD hM hl α) hH').le
    (zero_le_one.trans hu.1) hρ hr hu.2).2 x
  have h₁ : 1 ≤ L := hu.1
  have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hl).le
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hB (inv_pos.mpr hl)).le
  have he : (1+2*B)*b*l⁻¹*log H*(1+|log l|) = (1+2*B)*l⁻¹*L := by unfold L; ring
  rw [he]
  linarith only [h,h₂,h₃]

end ColdSheet.Three.Density
