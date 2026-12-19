/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Construction
import ColdSheet.Three.Stability.Rate
import ColdSheet.Three.Geometry.FullCount
import ColdSheet.Three.Early.Velocity
import ColdSheet.Three.Early.GlobalHolder

/-! # Theorem A(i) and (iv) from the uniform estimates of Sections 6 and 7

No assumption here concerns a limiting sheet, a pair of regularisations,
a particle trajectory or a force-integrability estimate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three
open Limit Stability
variable {Γ χ φ : Potential} {K : Field} {R : Sheet}

theorem existence_rates (hg : IsGreen Γ K) (hχ : Mollifier χ) (hφ : SmoothMeanZero φ)
    (hτ : 0 < tStar K φ) (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (w : Window) (T η C σ : ℝ),
      w.τ = tStar K φ → 0 ≤ w.start → 0 < w.h → w.h ≤ 1 → tStar K φ < T →
      w.C₀ * w.h ≤ κ → 0 ≤ w.η → w.η ≤ κ → 2*w.η ≤ η → 0 < η →
      1/64 ≤ w.aMin → 0 ≤ C → w.aMax ≤ 1/4 →
      20*C*σ ≤ 1 → T-w.start ≤ 1 → (T-w.start)^(1/4:ℝ) ≤ σ →
      (∀ t ∈ w.interval T, ∀ z ∈ w.interval t,
        Sheet.cut t w.start z ≤ σ * (w.α z - w.α t)) →
      w.η ≤ 1/4 →
      -- Hypothesis: the singular part of the linear estimate in Section 6.
      (∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ R w ε C) →
      -- Hypothesis: persistence of the bootstrap of Section 7.3.
      (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
        MapClass R Y w T) →
      ∃ (X : Sheet) (c₀ c M D : ℝ), 0 < c₀ ∧ 0 < c ∧ 0 < M ∧ 0 < D ∧
        Extension K φ X T ∧ MapClass R X w T ∧ Oscillation X (tStar K φ) T η ∧
        BallCount X (Icc 0 T) D ∧ SoftRate K χ φ X T (1/32) M ∧ LatticeRate K χ φ X T c₀ c M := by
  obtain ⟨κ,hκ,hbuild⟩ := construction hg hχ hφ hτ hc hi
  obtain ⟨ρ,hρ,hcount⟩ := Geometry.ball_count_full hτ hc hi
  refine ⟨min κ ρ,lt_min hκ hρ,?_⟩
  intro w T η C σ hw hs0 hh hh1 hT hc₀ hη hη' hη'' hp hmin hC hα hσ h1
    hshort hslope hsmall hlin hclass
  have hs' : w.start < tStar K φ := by rw [← hw,Window.start]; linarith
  have hs := hs'.le
  have hearly : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      ∀ t ∈ Icc 0 w.start, ∀ q, earlyError Y R t q ≤ ε^(1/8:ℝ) := by
    filter_upwards [Early.estimate hg hχ hc hi hs0 hs' (hs'.trans hT),Ioc_mem_nhdsGT zero_lt_one]
      with ε he hε Y hy t ht q
    exact (he Y hy t ht q).1.trans
      (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by norm_num))
  obtain ⟨D,hD,hd⟩ := hcount w hw (le_min_iff.mp hη').2 (le_min_iff.mp hc₀).2 hh hh1
  have hzero : Tendsto (fun ε : ℝ => ε^(1/8:ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const_nhds_zero
      (by norm_num)
  have hc' : Classical K φ R (Ico 0 w.τ) := hw.symm ▸ hc
  have hi' : Inputs R w.τ := hw.symm ▸ hi
  have hsτ : w.start < w.τ := hs'.trans_eq hw.symm
  obtain ⟨L,hL,hvel⟩ := Early.global_velocity hg hχ hc' hi' hs0 hsτ (hs'.trans hT)
  obtain ⟨B,hB,hhold⟩ := Early.global_holder hg hχ hc' hi' hs0 hsτ (hs'.trans hT) hmin
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T →
      velocityBound Y T L ∧ (∀ t ∈ Icc 0 T, HolderBound (A Y t) (1/64) B) ∧ MapClass R Y w T ∧
      BallCount Y (Icc 0 T) D := by
    filter_upwards [hclass,hvel,hhold,hearly,hzero.eventually (gt_mem_nhds (mul_pos hρ hh))] with ε hu' hv' ha' he he' Y hy
    have hm := hu' Y hy
    have hv := hv' Y hy hm
    have ha := ha' Y hy hm
    refine ⟨hv,ha,hm,hd Y T (regularity_of_smooth (hτ.trans hT) hy hL hv) ?_ hm⟩
    intro t ht q
    exact (max_le_iff.mp (max_le_iff.mp (he _ hy t ht q)).2).2.trans he'.le
  have ht' : 0 < w.τ := hw.symm ▸ hτ
  have hpos := position_estimate hg hχ ht' hc' (hw.symm ▸ hi) (hw.symm ▸ hT)
    hs0 (hw.symm ▸ hs) hL hD.le hC hα hσ h1 hshort hslope hsmall hlin (by
      filter_upwards [hb,hearly] with ε hb' he Y hy
      have h := hb' Y hy
      exact ⟨h.1,h.2.2.1,h.2.2.2,he Y hy⟩)
  obtain ⟨d,hd',hd''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  have hchoose : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioo (0:ℝ) d ∧ δ ∈ Ioc (0:ℝ) 1 ∧
      PositionEstimate K χ φ T (1/32) 2 δ :=
    (Eventually.and (Ioo_mem_nhdsGT (show 0 < d from hd'))
      (Eventually.and (Ioc_mem_nhdsGT zero_lt_one) hpos))
  obtain ⟨δ,hδ,hδ1,hp'⟩ := hchoose.exists
  obtain ⟨X,c₀,c,M,hc₁,hc₂,hM,hX,hmap,ho,hcnt,hsoft,hlat⟩ :=
    hbuild w T η (1/32) 2 L (1/64) B δ D hw hs0 hs hT (le_min_iff.mp hc₀).1 hη
      (le_min_iff.mp hη').1 hη'' hp (by norm_num) (by norm_num) hL (by norm_num) hB.le hδ1 hD
      (fun _ hε => hd'' ⟨hε.1,hε.2.trans_lt hδ.2⟩) hp'
  exact ⟨X,c₀,c,M,8*D,hc₁,hc₂,hM,by positivity,hX,hmap,ho,hcnt,hsoft,hlat⟩

end ColdSheet.Three
