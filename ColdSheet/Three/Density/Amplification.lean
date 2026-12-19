/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Contrast
import ColdSheet.Three.Density.RankWave

/-! # A growing amplitude and tracking up to the first contrast threshold -/
noncomputable section
open Set Real Filter
open scoped ContDiff
namespace ColdSheet.Three.Density

theorem shortWave_of_amplification {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    -- Hypothesis: Sections 11.1–11.3. Construct a growing amplitude and track
    -- the deformation to error at most (log l)⁻² through the first threshold.
    (happrox : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (X : Sheet) (T t₀ C : ℝ) (W : ℝ → Field),
        Classical K φ X (Ico 0 T) ∧ t₀ ∈ Ico 0 T ∧ 0 < C ∧
        ContDiffOn ℝ ∞ (Function.uncurry W) (Ico 0 T ×ˢ univ) ∧
        (∀ t ∈ Ico 0 T, Periodic3 (W t)) ∧ (∀ q, W 0 q i = 0) ∧
        (∃ p, 1 ≤ W t₀ p i) ∧
        ∀ᶠ l : ℕ in atTop, ∀ a ∈ Ioc (0:ℝ) t₀, (∃ p, W a p i = 1 - 1/(log l)^2) →
          (∀ s ∈ Ico 0 a, ∀ q, W s q i < 1 - 1/(log l)^2) →
          ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
            (∀ s ∈ Ico 0 S, s ≤ a → ∀ q v, ‖A X s q
              (v + (cos (freq l * q i) * v i) • W s q) - A Y s q v‖ ≤ 1/(log l)^2 * ‖v‖) ∧
            (a < S → ∀ q, ‖DV Y a q‖ ≤ C)) :
    ShortWave K := by
  apply shortWave_of_rank_wave hg
  intro φ hφ
  obtain ⟨i,hi⟩ := happrox φ hφ
  refine ⟨i,?_⟩
  intro δ hd hu
  obtain ⟨X,T,t₀,C,W,hX,ht₀,hC,hc,hp,h0,h₁,happ⟩ := hi δ hd hu
  obtain ⟨B,_,hb⟩ := amplitude_bounds (i := i) ht₀.2 hc hp
  refine ⟨X,T,t₀,max C B,hX,ht₀.2,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [happ,log_two_scale 1 zero_lt_one] with l hl hs
  have hd' : 1-1/(log l)^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr (hs.2.2.2.1.trans_lt (by norm_num)),sub_le_self _ hs.2.1.le⟩
  obtain ⟨a,ha,hmax,hprefix⟩ := contrast_time ht₀ hd' hc.continuousOn hp h0 h₁
  refine ⟨a,ha,W,?_,?_,hmax,?_⟩
  · exact fun s h q => ((hb s ⟨h.1,h.2.trans ha.2⟩).1 q).trans (le_max_right _ _)
  · exact fun p q => ((hb a ⟨ha.1.le,ha.2⟩).2 p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  intro S Y hY
  obtain ⟨h₁,h₂⟩ := hl a ha hmax hprefix S Y hY
  exact ⟨h₁,fun has q => (h₂ has q).trans (le_max_left _ _)⟩

end ColdSheet.Three.Density
