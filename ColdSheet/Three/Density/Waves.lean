/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Dyadic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The absolute short-wave norm estimate of Theorem B -/
noncomputable section
open Real Filter
open scoped ContDiff
namespace ColdSheet.Three.Density

def freq (l : ℕ) : ℝ := l * (2 * π)
def amplitude (δ : ℝ) (l : ℕ) : ℝ := δ * ((l : ℝ) ^ 2)⁻¹ * freq l
def mode (i : Fin 3) (δ : ℝ) (l : ℕ) : Potential :=
  fun q => -(δ * ((l : ℝ)^2)⁻¹) * cos (freq l * q i)

lemma wave_eq (φ : Potential) (i : Fin 3) (δ : ℝ) (l : ℕ) :
    wave φ i δ l = φ + mode i δ l := by
  ext q
  simp only [wave, Pi.add_apply, mode, freq, neg_mul, sub_eq_add_neg]

lemma wave_sub (φ : Potential) (i : Fin 3) (δ : ℝ) (l : ℕ) :
    wave φ i δ l - φ = mode i δ l := by
  rw [wave_eq, add_sub_cancel_left]

lemma mode_smooth (i : Fin 3) (δ : ℝ) (l : ℕ) : ContDiff ℝ ∞ (mode i δ l) := by
  have h : ContDiff ℝ ∞ (fun q : E => q i) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul ((contDiff_const.mul h).cos)

lemma mode_gradient (i : Fin 3) (δ : ℝ) (l : ℕ) :
    u₀ (mode i δ l) = sinusoid i (freq l) (amplitude δ l) := by
  funext q
  have hp : HasFDerivAt (fun z : E => z i) (EuclideanSpace.proj i : E →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt
  have hd := ((hp.const_mul (freq l)).cos.const_mul (-(δ * ((l : ℝ)^2)⁻¹))).fderiv
  apply ext_inner_right ℝ
  intro z
  unfold u₀ mode
  rw [inner_gradient_left, hd, sinusoid, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp only [smul_apply, smul_eq_mul, map_one, one_mul,
    amplitude]
  change -(δ * ((l : ℝ)^2)⁻¹) * (-sin (freq l * q i) * (freq l * z i)) =
    δ * ((l : ℝ)^2)⁻¹ * freq l * sin (freq l * q i) * z i
  ring

lemma amplitude_est {δ : ℝ} (hd : 0 ≤ δ) {l : ℕ} (hl : 0 < l) :
    0 ≤ amplitude δ l ∧ amplitude δ l ≤ δ * (2 * π) ∧
    amplitude δ l * freq l = δ * (2 * π)^2 := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hf : 0 < freq l := mul_pos hl' Real.two_pi_pos
  have h : amplitude δ l = δ * (2 * π) / l := by
    rw [amplitude, freq]
    field_simp
  rw [h]
  refine ⟨div_nonneg (mul_nonneg hd two_pi_pos.le) hl'.le,
    div_le_self (mul_nonneg hd two_pi_pos.le) (by exact_mod_cast hl), ?_⟩
  rw [freq]
  field_simp

def waveC : ℝ := 2 * π + 24 * (2 * π)^2
lemma waveC_pos : 0 < waveC := add_pos_of_pos_of_nonneg two_pi_pos
  (mul_nonneg (by norm_num) (sq_nonneg _))

lemma mode_budget (i : Fin 3) {δ : ℝ} (hd : 0 ≤ δ) {l : ℕ} (hl : 0 < l) :
    ∃ (a B : ℝ) (p : ℕ → ℝ), a+B ≤ waveC * δ ∧
      (∀ q, ‖u₀ (mode i δ l) q‖ ≤ a) ∧ 0 ≤ p 0 ∧ (∀ j, p j ≤ B) ∧
      ∀ j q v, ‖v‖ ≤ scale j →
        ‖secondDiff (u₀ (mode i δ l)) q v‖ ≤ scale j * (p (j+1) - p j) := by
  rw [mode_gradient]
  obtain ⟨ha, hu, he⟩ := amplitude_est hd hl
  have hw : 0 ≤ freq l := mul_nonneg (Nat.cast_nonneg _) two_pi_pos.le
  have hwB := weight_bounds hw (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) ha) hw)
  refine ⟨amplitude δ l, 24 * amplitude δ l * freq l, _, ?_, sine_norm i _ _ ha,
    (hwB 0).1, fun j => (hwB j).2, sine_second i _ _ hw ha⟩
  rw [mul_assoc 24, he, waveC]
  exact (add_le_add_left hu _).trans_eq (by ring)

theorem wave_norm_le (φ : Potential) (i : Fin 3) {δ : ℝ} (hd : 0 ≤ δ)
    {l : ℕ} (hl : 0 < l) : bNorm (wave φ i δ l - φ) ≤ waveC * δ := by
  rw [wave_sub]
  obtain ⟨_, _, p, h, ha, h₀, hB, hs⟩ := mode_budget i hd hl
  exact (bNorm_le _ p ha h₀ hB hs).trans h

lemma u₀_modes (i k : Fin 3) (δ : ℝ) (l m : ℕ) :
    u₀ (mode i δ l + mode k δ m) = u₀ (mode i δ l) + u₀ (mode k δ m) := by
  funext q
  apply ext_inner_right ℝ
  intro z
  have ha := (mode_smooth i δ l).differentiable (by simp) q
  have hb := (mode_smooth k δ m).differentiable (by simp) q
  simp only [u₀, Pi.add_apply, inner_add_left, inner_gradient_left, fderiv_add ha hb,
    add_apply]

lemma second_add (f g : Field) (q v : E) :
    secondDiff (f+g) q v = secondDiff f q v + secondDiff g q v := by
  simp only [secondDiff, Pi.add_apply, smul_add]
  abel

/-- This also handles density at a constant background, by adding a fixed
low mode before invoking the short-wave construction. -/
theorem pair_norm_le (i k : Fin 3) {δ : ℝ} (hd : 0 ≤ δ) {l m : ℕ}
    (hl : 0 < l) (hm : 0 < m) :
    bNorm (mode i δ l + mode k δ m) ≤ 2 * waveC * δ := by
  obtain ⟨a, B, p, h, ha, h₀, hB, hs⟩ := mode_budget i hd hl
  obtain ⟨a', B', p', h', ha', h₀', hB', hs'⟩ := mode_budget k hd hm
  refine le_trans (bNorm_le _ (p + p') (A := a+a') ?_ (add_nonneg h₀ h₀')
    (fun j => add_le_add (hB j) (hB' j)) ?_) ?_
  · intro q
    rw [u₀_modes, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (ha q) (ha' q))
  · intro j q v hv
    rw [u₀_modes, second_add]
    refine ((norm_add_le _ _).trans (add_le_add (hs j q v hv) (hs' j q v hv))).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  · linarith

end ColdSheet.Three.Density
