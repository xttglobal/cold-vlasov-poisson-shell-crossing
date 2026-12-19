/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Torus
import Mathlib.MeasureTheory.Function.Floor

/-! # A coordinate of the cubic mesh

The cell lemmas below are from ColdSheet/Lattice.lean, lines 223–283,
specialised here to avoid importing the entire one-dimensional theory. -/
open MeasureTheory Set
namespace ColdSheet.Three.Sheet

variable {N : ℕ} (hN : 0 < N)

/-- Sheet index of label `q`: `⌊N q⌋`, capped at `N - 1`. -/
noncomputable def cellIdx (q : ℝ) : Fin N :=
  ⟨min ⌊(N : ℝ) * q⌋₊ (N - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)⟩

lemma measurable_cellIdx : Measurable (cellIdx hN) := by
  have : cellIdx hN = (fun n : ℕ => (⟨min n (N - 1), lt_of_le_of_lt (min_le_right _ _)
      (Nat.sub_lt hN one_pos)⟩ : Fin N)) ∘ (fun q : ℝ => ⌊(N : ℝ) * q⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

lemma cellIdx_mem {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    ((cellIdx hN q : ℕ) : ℝ) ≤ N * q ∧ (N : ℝ) * q < (cellIdx hN q : ℕ) + 1 := by
  have hNq : 0 ≤ (N : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq.1
  have hlt : ⌊(N : ℝ) * q⌋₊ ≤ N - 1 := by
    have : ⌊(N : ℝ) * q⌋₊ < N := by
      rw [Nat.floor_lt hNq]
      have := mul_lt_mul_of_pos_left hq.2 (by exact_mod_cast hN : (0 : ℝ) < N)
      simpa using this
    omega
  simp only [cellIdx, min_eq_left hlt]
  exact ⟨Nat.floor_le hNq, Nat.lt_floor_add_one _⟩

lemma cellIdx_preimage (j : Fin N) :
    cellIdx hN ⁻¹' {j} ∩ Ico (0 : ℝ) 1 = Ico ((j : ℝ) / N) (((j : ℝ) + 1) / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  ext q
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ico]
  constructor
  · rintro ⟨rfl, hq⟩
    obtain ⟨h1, h2⟩ := cellIdx_mem hN hq
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hNpos]; linarith
    · rw [lt_div_iff₀ hNpos]; linarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hNpos] at h1
    rw [lt_div_iff₀ hNpos] at h2
    have hj : (j : ℕ) + 1 ≤ N := j.2
    have hjr : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have hq0 : 0 ≤ q := by
      have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      nlinarith
    have hq1 : q < 1 := by nlinarith
    refine ⟨?_, hq0, hq1⟩
    apply Fin.ext
    have hfl : ⌊(N : ℝ) * q⌋₊ = j := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    simp only [cellIdx, hfl]
    omega

/-- The label law restricted to cell `j` has mass `1/N`. -/
lemma cell_measure (j : Fin N) :
    (volume.restrict (Ico (0 : ℝ) 1)) (cellIdx hN ⁻¹' {j}) = (N : ENNReal)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Measure.restrict_apply ((measurable_cellIdx hN) (measurableSet_singleton j)),
    cellIdx_preimage, Real.volume_Ico]
  rw [show ((j : ℝ) + 1) / N - (j : ℝ) / N = (N : ℝ)⁻¹ by field_simp; ring,
    ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]

end ColdSheet.Three.Sheet
