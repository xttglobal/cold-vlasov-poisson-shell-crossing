/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Frame
import ColdSheet.Three.Interfaces
import ColdSheet.Three.Torus
import Mathlib.Analysis.Calculus.MeanValue

/-! # Existence on arbitrary finite intervals of the softened cubic lattice -/
noncomputable section
open Set
open scoped NNReal
namespace ColdSheet.Three.Sheet

variable {K : Field} {χ φ : Potential} {ε B T : ℝ} {n : ℕ}

def accel (H : Field) (x : Index n → E) (i : Index n) : E :=
  (((n : ℝ)^3)⁻¹) • ∑ j, H (x i - x j)

lemma norm_mean_le (hn : 0 < n) (f : Index n → E) (hb : ∀ i, ‖f i‖ ≤ B) :
    ‖(((n : ℝ)^3)⁻¹) • ∑ j, f j‖ ≤ B := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => hb i)) (by positivity)).trans
  simp only [Finset.sum_const,Finset.card_univ,Index,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,← mul_assoc,inv_mul_cancel₀ (by positivity : (n : ℝ)^3 ≠ 0),
    one_mul,le_refl]

lemma norm_accel_le (hn : 0 < n) (h : ∀ z, ‖K z‖ ≤ B) (x : Index n → E) (i : Index n) :
    ‖accel K x i‖ ≤ B := norm_mean_le hn _ fun j => h (x i - x j)

lemma accel_lip (hn : 0 < n) {L : ℝ≥0} (hL : LipschitzWith L K)
    (x y : Index n → E) :
    ‖accel K x - accel K y‖ ≤ (2 * L) * ‖x-y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply,accel,accel,← smul_sub,← Finset.sum_sub_distrib]
  apply norm_mean_le hn
  intro j
  refine (hL.norm_sub_le _ _).trans ?_
  rw [sub_sub_sub_comm, mul_comm (2:ℝ), mul_assoc,two_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) L.coe_nonneg
  exact add_le_add (norm_le_pi_norm (x-y) i) (norm_le_pi_norm (x-y) j)

lemma soft_bdd (hs : SoftBounds K χ) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖softened K χ ε z‖ ≤ M := by
  obtain ⟨C,hC,hb⟩ := hs.2 0
  have he := hε.1
  refine ⟨C / ε^2, by positivity,fun z => ?_⟩
  have h := hb ε hε z
  rw [norm_iteratedFDeriv_zero,Nat.add_zero] at h
  exact h.trans (div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ he.le (le_add_of_nonneg_right (td_nonneg _ _)) _))

lemma soft_lip (hs : SoftBounds K χ) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ L : ℝ≥0, LipschitzWith L (softened K χ ε) := by
  obtain ⟨C,hC,hb⟩ := hs.2 1
  have he := hε.1
  refine ⟨⟨C / ε^3,by positivity⟩, lipschitzWith_of_nnnorm_fderiv_le
    ((hs.1 ε he).differentiable (by simp)) (fun z => ?_)⟩
  change ‖fderiv ℝ (softened K χ ε) z‖ ≤ C / ε^3
  have h := hb ε hε z
  rw [norm_iteratedFDeriv_one] at h
  exact h.trans (div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ he.le (le_add_of_nonneg_right (td_nonneg _ _)) _))

theorem lattice_exists (hs : SoftBounds K χ) (hε : ε ∈ Ioc (0:ℝ) 1) (φ : Potential)
    (hn : 0 < n) (hT : 0 ≤ T) :
    ∃ P : Particles n, Lattice K χ ε φ P T := by
  obtain ⟨M,hM,hb⟩ := soft_bdd hs hε
  obtain ⟨L,hL⟩ := soft_lip hs hε
  have hnorm (x : Index n → E) : ‖accel (softened K χ ε) x‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr (norm_accel_le hn hb x)
  obtain ⟨x,v,hx,hv,hd⟩ := newton_exists hT hM (by positivity : 0 ≤ 2*(L:ℝ))
    hnorm (accel_lip hn hL) grid (fun i => u₀ φ (grid i))
  refine ⟨⟨x,v⟩, fun i => ⟨congrFun hx i,congrFun hv i,fun t ht => ?_⟩⟩
  exact ⟨hasDerivWithinAt_pi.mp (hd t ht).1 i,hasDerivWithinAt_pi.mp (hd t ht).2 i⟩

end ColdSheet.Three.Sheet
