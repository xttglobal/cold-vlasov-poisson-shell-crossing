/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Data

/-! # Density from short waves, including the constant datum -/
noncomputable section
open Filter MeasureTheory
namespace ColdSheet.Three.Density

theorem shortWave_of_eventual_rank {K : Field}
    (hrank : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ l : ℕ in atTop, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
        ∀ T Y, Classical K (wave φ i δ l) Y (Set.Ico 0 T) →
          ∀ t ∈ Set.Ico 0 T, ∀ q, J Y t q ≤ ε → c ≤ σ₂ (A Y t q)) :
    ShortWave K := by
  refine ⟨waveC, waveC_pos, ?_⟩
  intro φ hφ
  obtain ⟨i,hi⟩ := hrank φ hφ
  refine ⟨i, ?_⟩
  intro δ hd hu
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_datum hφ i δ, hi δ hd hu] with l hl h r
  exact ⟨⟨h,r⟩, wave_norm_le φ i hd.le hl⟩

private lemma tiny {C r : ℝ} (hc : 0 < C) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C * δ < r := by
  obtain ⟨δ,hδ,h⟩ := exists_between (lt_min zero_lt_one (div_pos hr hc))
  exact ⟨δ,hδ,(lt_min_iff.mp h).1,
    (mul_comm C δ).trans_lt ((lt_div_iff₀ hc).mp (lt_min_iff.mp h).2)⟩

/-- A constant mean-zero potential is zero because dq has unit mass. -/
lemma eq_zero_of_constant {φ : Potential} (hp : SmoothMeanZero φ)
    (hc : ¬ ∃ x y, φ x ≠ φ y) : φ = 0 := by
  push Not at hc
  have he : φ = fun _ => φ 0 := funext fun q => hc q 0
  have hm := hp.2.2
  rw [he] at hm
  have hz : φ 0 = 0 := by simpa using hm
  exact funext fun q => (hc q 0).trans hz

theorem denseG_of_shortWave {K : Field} (hs : ShortWave K) : DenseG K := by
  obtain ⟨C,hC,h⟩ := hs
  intro φ hp r hr
  by_cases hc : ∃ x y, φ x ≠ φ y
  · obtain ⟨δ,hd,hu,he⟩ := tiny hC hr
    obtain ⟨i,hi⟩ := h φ ⟨hp,hc⟩
    obtain ⟨l,hg,hl⟩ := (hi δ hd hu).exists
    exact ⟨_,hg,hl.trans_lt he⟩
  · rw [eq_zero_of_constant hp hc]
    obtain ⟨δ,hd,hu,he⟩ := tiny (mul_pos zero_lt_two waveC_pos) hr
    obtain ⟨i,hi⟩ := h _ (mode_datum 0 hd Nat.one_pos)
    obtain ⟨l,⟨hg,_⟩,hl⟩ := ((hi δ hd hu).and (eventually_gt_atTop 0)).exists
    refine ⟨_,hg,?_⟩
    rw [sub_zero, wave_eq]
    exact (pair_norm_le 0 i hd.le Nat.one_pos hl).trans_lt he

end ColdSheet.Three.Density
