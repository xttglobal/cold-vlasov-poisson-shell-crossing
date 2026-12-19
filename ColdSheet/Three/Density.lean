/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Openness
import ColdSheet.Three.Density.Amplification
import ColdSheet.Three.Density.DirectionLimit
import ColdSheet.Three.Density.WaveReduction
import ColdSheet.Three.Before
import ColdSheet.Three.Scale.Clock
import ColdSheet.Three.Track.Result

import ColdSheet.Three.Approx.Result
import ColdSheet.Three.Scale.DSum
import ColdSheet.Three.Scale.Force
import ColdSheet.Three.Scale.Ranked
import ColdSheet.Three.Scale.Inverse

/-! # Openness and density on the three-torus -/
noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

theorem root_scales {Γ : Potential} {K : Field} (hg : IsGreen Γ K) :
    ∀ φ, InG K φ → ∀ X, Classical K φ X (Ico 0 (tStar K φ)) →
      Inputs X (tStar K φ) → ∃ η C r : ℝ, 0 < η ∧ 0 < C ∧ 0 < r ∧
      ∀ t ∈ Ico 0 (tStar K φ), ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
      (∀ q, l ≤ jac Y q) → ∀ j, scale j < r →
        modulus (F K Y) (scale j) ≤ C / (l * Real.sqrt l) * (2 + seminorm Y) * envelope Y (scale j) := by
  intro φ hφ X hx hi
  obtain ⟨M,c,η,k₀,hm,hc,hη,hrank⟩ := Scale.ranked_near hφ hx hi
  obtain ⟨C,b⟩ := Scale.bounds
  obtain ⟨P,hP,hmodel⟩ := Scale.model_bound hm
  obtain ⟨A₀,hA,hD⟩ := Scale.D_sum hm b hc k₀
  obtain ⟨R,hR,hforce⟩ := Scale.force_modulus hg hm b hA hP
  refine ⟨η,R,1,hη,hR,zero_lt_one,?_⟩
  intro t ht Y hy hs hb hnear l hl hf j _
  obtain ⟨hd,hr⟩ := hrank t ht Y hs hnear
  obtain ⟨n,h,hloss⟩ := hmodel hy hs hb hd hl hf
  exact hforce h hloss (hD h hr) j

theorem densityResult {Γ : Potential} {K : Field} (hg : IsGreen Γ K) : TheoremB K := by
  have hw := shortWave_of_early_tracking hg (tracking_of_amplitude hg (amplitude_exists hg))
  exact ⟨openG_of_root_scales hg (root_scales hg), denseG_of_shortWave hw, hw⟩

end ColdSheet.Three.Density
