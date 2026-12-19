/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Defect
import ColdSheet.Three.Track.ModelHolder

/-! Control of one acceleration error on a classical prefix. -/
noncomputable section
open Set Real Filter
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ φ : Potential} {K : Field} {M D C L g u κ U δ : ℝ}

lemma exponent_le {l : ℕ} (hl : 0 < (l:ℝ)) (hM : 1 ≤ M) (hu : 1/(l:ℝ) ≤ u) (D : ℝ) :
    exp ((D+3)*log l) ≤ M*u*exp ((D+4)*log l) := by
  have he : exp (-log l) ≤ M*u := by
    rw [exp_neg,exp_log hl,← one_div]
    exact hu.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 1/(l:ℝ)).trans hu) hM)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (exp_pos ((D+4)*log l)).le)
  rw [← exp_add]
  congr 1
  ring

lemma coefficient_le (hC : 0 < C) (hM : 1 ≤ M) (hk : 0 < κ) (hg : 0 < g)
    (hL : 1 ≤ L) (hu : 0 ≤ u) (D : ℝ) :
    C*(M*u)/(κ*g)*(1+(D+4)*L) ≤
      (C*M/κ*(1+(D+4)))*L*u/g := by
  have hm := zero_lt_one.trans_le hM
  refine (mul_le_mul_of_nonneg_left (show 1+(D+4)*L ≤ (1+(D+4))*L by linarith)
    (by positivity : 0 ≤ C*(M*u)/(κ*g))).trans_eq ?_
  ring

theorem acceleration_estimate (hg : IsGreen Γ K) (hφ : Datum φ) (i : Fin 3)
    (hδ : 0 < δ) (hM : 1 ≤ M) (hk : 0 < κ) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ {Y : Sheet} {t : ℝ},
      Classical K (wave φ i δ l) Y (Ico 0 t) → t ≤ U →
      (∀ s ∈ Ico 0 t, ∀ q, ‖A Y s q‖ ≤ 2*M ∧ κ*(t-s) ≤ J Y s q ∧ 1/(l:ℝ) ≤ J Y s q) →
      ∀ s ∈ Ico 0 t, ∀ (g u : ℝ) (P B : E → Mat) (Z : Field),
      0 < g → κ*g ≤ 1 → 1/(l:ℝ) ≤ u →
      (∀ q, κ*g ≤ J Y s q) → (∀ q, ‖A Y s q - P q‖ ≤ u) →
      (∀ q, ‖P q‖ ≤ M) → (∀ q, ‖B q‖ ≤ M) →
      (∀ q i j, residual (P q) (B q) i j = 0) →
      Periodic3 Z → ContDiff ℝ ∞ Z → (∀ q, ‖fderiv ℝ Z q - B q‖ ≤ M/l) →
      HolderBound B (1/2) ((2+2*π)*M*l) →
      ∀ q, ‖accelDeriv K Y s q - B q‖ ≤ C*log l*u/g := by
  have hm := zero_lt_one.trans_le hM
  have h2m : 0 < 2*M := by positivity
  obtain ⟨C,hC,hdef⟩ := defect_bound hg h2m
  obtain ⟨D,hD,hpoly⟩ := force_polynomial hg hφ i hδ hU h2m hk
  have hd := zero_lt_one.trans_le hD
  refine ⟨C*M/κ*(1+(D+4)),by positivity,?_⟩
  filter_upwards [hpoly,initial_log (by norm_num : (0:ℝ) < 1/2)
    (by positivity : 0 < (2+2*π)*M),eventually_gt_atTop (0:ℕ)] with l hpol hl hl'
  intro Y t hY ht hbound s hs g u P B Z hgap hgap' hu hj hy hp hb hr hz hz' hz'' hhold q
  have hlr : 1 ≤ (l:ℝ) := by exact_mod_cast hl'
  have hpl := zero_lt_one.trans_le hlr
  have hpU : 0 ≤ u := (by positivity : 0 ≤ 1/(l:ℝ)).trans hu
  have hP : M ≤ 2*M := by linarith
  have hZ (p) : ‖fderiv ℝ Z p‖ ≤ 2*M := by
    have hle : M/(l:ℝ) ≤ M := div_le_self hm.le hlr
    exact (norm_le_norm_sub_add _ (B p)).trans
      ((add_le_add ((hz'' p).trans hle) (hb p)).trans_eq (two_mul _).symm)
  have hB : HolderBound B (1/2) (exp (2*log l)) := by
    have he : (2+2*π)*M*l ≤ exp (2*log l) := by simpa only [mul_one_div_cancel (by norm_num : (2:ℝ) ≠ 0),one_mul] using hl.2
    exact fun p r => (hhold p r).trans (mul_le_mul_of_nonneg_right he (rpow_nonneg (td_nonneg _ _) _))
  have hQ := holder_difference hD hl.1 (hpol hY ht hbound s hs) hB
  have hL := zero_lt_one.trans_le hl.1
  refine (hdef (Y.x s) Z P B (M*u) (κ*g) _ ((D+4)*log l) (hY.1.2.1 _ hs).1
    (slice_smooth hY.1.2.2.1 hs) hz hz' (mul_nonneg hm.le hpU) (mul_pos hk hgap) hgap'
    (exp_pos _).le (by positivity) (exponent_le hpl hM hu D) hj
    (fun p => (hbound s hs p).1) hZ (fun p => (hp p).trans hP) (fun p => (hb p).trans hP)
    hr (fun p => (hy p).trans (le_mul_of_one_le_left hpU hM)) ?_ hQ q).trans
    (coefficient_le hC hM hk hgap hl.1 hpU D)
  intro p
  refine (hz'' p).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hu hm.le

end ColdSheet.Three.Density.Track
