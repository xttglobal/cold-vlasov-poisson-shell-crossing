/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Late
import ColdSheet.Three.Stability.Initial
import ColdSheet.Three.Stability.Comparison
import ColdSheet.Three.Stability.Consistency
import ColdSheet.Three.Sheet.Mixture
import ColdSheet.Three.Geometry.ChordInverse

/-! # Uniform Cauchy rate for all pairs of smooth regularisations -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Stability
open Sheet
variable {K : Field} {Γ χ φ : Potential} {R : Sheet} {w : Window}
    {T C L σ D : ℝ}

theorem position_estimate (hg : IsGreen Γ K) (hχ : Mollifier χ) (hτ : 0 < w.τ)
    (hc : Classical K φ R (Ico 0 w.τ)) (hi : Inputs R w.τ) (hT : w.τ < T)
    (hs0 : 0 ≤ w.start) (hs : w.start ≤ w.τ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hα : w.aMax ≤ 1/4)
    (hσ : 20*C*σ ≤ 1) (h1 : T-w.start ≤ 1) (hshort : (T-w.start)^(1/4:ℝ) ≤ σ)
    (hslope : ∀ t ∈ w.interval T, ∀ z ∈ w.interval t, cut t w.start z ≤ σ * (w.α z - w.α t))
    (hη : w.η ≤ 1/4)
    (hlin : ∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ R w ε C)
    (hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ X, SoftSheet K χ ε φ X T →
      Limit.velocityBound X T L ∧ MapClass R X w T ∧ BallCount X (Icc 0 T) D ∧
      ∀ t ∈ Icc 0 w.start, ∀ q, earlyError X R t q ≤ ε^(1/8:ℝ)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Limit.PositionEstimate K χ φ T (1/32) 2 δ := by
  have hT0 := hτ.trans hT
  obtain ⟨A,_,hcons⟩ := consistency hg hχ hT0.le hD
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hb.and (hlin.and (hcons.and (small_powers A))))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr ε hε Y hY e he X hX
  obtain ⟨hY',hlin',hcons',hB,hsm,hsm'⟩ := hu (show ε ∈ Ioo (0:ℝ) δ from
    ⟨hε.1,hε.2.trans_lt hr.2⟩)
  have hX' := (hu (show e ∈ Ioo (0:ℝ) δ from ⟨he.1,(he.2.trans hε.2).trans_lt hr.2⟩)).1
  obtain ⟨hvx,hMX,hDX,hex⟩ := hX' _ hX
  obtain ⟨hvy,hMY,_,hey⟩ := hY' _ hY
  have hx := Limit.regularity_of_smooth hT0 hX hL hvx
  have hy := Limit.regularity_of_smooth hT0 hY hL hvy
  obtain ⟨hpos,hstart,hvel⟩ := initial_errors hx hy ⟨hs0,hs.trans hT.le⟩ he hB hsm hex hey
  have hmap {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) := mapClass_mix (Geometry.endpoint_periodic hτ hc hi).1 hi.2.2.1
    (Geometry.endpoint_continuous hτ hi).1 hMX hMY ha
  exact comparison hg hχ he hX hY hT0 hL hvx hvy (fun _ hl => hmap hl) hlin' hC hα
    hσ h1 hshort hslope hs0 (late_increment hτ hc hi hMX hMY hη) hB hpos hstart hvel
    (fun q => (hcons' e he X hx hDX q).trans hsm')

end ColdSheet.Three.Stability
