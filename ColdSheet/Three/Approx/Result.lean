/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Energy
import ColdSheet.Three.Approx.FirstLevel
import ColdSheet.Three.Approx.Physical
import ColdSheet.Three.Before.Continuation
import ColdSheet.Three.Track.Target

/-! The unbounded integrated normal energy selects a single direction before
the amplitude scale is fixed. Pass the desired level on a compact prefix,
then use its first hitting time and the uniform lower bound on growth. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three
open Approx Density

private theorem wave_direction {Γ φ : Potential} {K : Field} {X : Sheet} {T : ℝ}
    (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hn : Tendsto (fun s => ⨅ q, J X s q) (𝓝[<] T) (𝓝 0)) :
    ∃ i : Fin 3, ∀ a : ℝ, 0 < a → ∃ q, ∃ t ∈ Ico (0:ℝ) T, 1 ≤ a * contrast X i q t := by
  refine dominant_direction (T := T) (P := fun i q s => ‖waveNormal X i s q‖^2)
    (Q := fun i q s => normalRate X i s q) (b := contrast X) (μ := fun i q s => gain X i s q)
    (state_time hx) ?_ ?_ (energy_unbounded hg hφ hx hT hn)
  · intro i q
    obtain ⟨h₁,h₂⟩ := state_initial hx hT i q
    exact ⟨by rw [contrast,h₁]; rfl,h₂⟩
  · intro i q t ht
    exact ⟨sq_nonneg _,(rate_pos hx (Ioo_subset_Ico_self ht) i q).le,
      contrast_deriv hx ht i q,(state_deriv hx ht i q).2⟩

theorem Density.amplitude_exists {Γ : Potential} {K : Field} (hg : IsGreen Γ K) :
    ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 → WaveAmplitude K φ i δ := by
  intro φ hφ
  obtain ⟨_,hT,X,hx,hn⟩ := firstCrossing_complete hg φ hφ
  obtain ⟨i,hi⟩ := wave_direction hg hφ hx hT hn
  refine ⟨i,?_⟩
  intro δ hδ _
  let a := δ*(2*π)^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨q,U,hU,hu⟩ := hi (a/2) (by positivity)
  have hbig : 1 < a * contrast X i q U := by linarith only [hu]
  obtain ⟨c,hc,hl⟩ := first_level hx hU ha (i := i) ⟨q,hbig⟩
  exact ⟨X,tStar K φ,U,c,labelWave X i a,displacement X i a,waveVelocity X i a,
    waveAccel K X i a,hx,hU,hc,labelWave_smooth hx i a,waveAccel_smooth hx i a,
    waveVelocity_continuous hx i a,fun _ ht => physical_periodic hg hx i a ht,
    physical_zero hx hT i a,fun _ ht => physical_deriv hg hφ hx i a ht,
    fun _ ht p => ⟨rfl,physical_formula hx i a ht p⟩,hl⟩

end ColdSheet.Three
