/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Flow
import ColdSheet.Three.Before.Collapse
import ColdSheet.Three.Before.Maximal
import ColdSheet.Three.Interfaces

/-! # Consequences of the Poisson identity on classical sheets -/
noncomputable section
open Set Filter Real ColdSheet.Rank2
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {K : Field} {Γ φ : Potential} {T : ℝ} {X : Sheet}

/-- The lifespan bound is uniform over all classical intervals for the same
datum. It requires no theory of existence or continuation. -/
theorem boundedTimes_of_tidal (hg : IsGreen Γ K) (hK : TidalIdentity K) (hφ : Datum φ) :
    BddAbove (times K φ) := by
  obtain ⟨q,hq⟩ := compression hg hφ
  let m := -(coords (fderiv ℝ (u₀ φ) q)).trace
  have hm : 0 < m := neg_pos.mpr hq
  refine ⟨3 / m, ?_⟩
  rintro S ⟨_,Y,hY⟩
  obtain ⟨H,hH⟩ := hY.labelFlow hφ.1.2.1 hK q
  have hv : (vPath Y q 0).trace ≤ -m := by rw [initial_vPath hY.1.1]; simp [m]
  by_contra! hs
  have h0 : 0 < 3 / m := div_pos (by norm_num) hm
  have hcross := hH.crossing hv (show 3 / m ∈ Ico 0 S from ⟨h0.le,hs⟩)
  have hle := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr h0.le)
    (show 0 ≤ m / 3 from div_nonneg hm.le (by norm_num))
  exact (not_le_of_gt hcross) ((show 1 = m / 3 * (3 / m) by field_simp).le.trans hle)

/-- The rank condition exactly as stated in Section 2, applied before any
limit has been taken. -/
theorem jacobian_of_tidal (hK : TidalIdentity K) (hφ : InG K φ)
    (hX : Classical K φ X (Ico 0 T)) (hT : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c * (T - t) ≤ J X t q := by
  obtain ⟨⟨⟨hp,hc,_⟩,_⟩,c,ε,hc',hε,hr⟩ := hφ
  obtain ⟨Θ,hΘ⟩ := lap_bound hp hc
  choose H hH using hX.labelFlow hc hK
  obtain ⟨κ,hκ,hbound⟩ := det_lower_uniform hH hT hc' hε
    (fun q t ht hj => rankTwo_of_σ₂ _ hc'.le (hr T X hX t ht q ((aPath_det X q t) ▸ hj)))
    (fun q => by rw [initial_vPath hX.1.1]; exact hΘ _)
  exact ⟨κ,hκ,fun t ht q => (hbound q t ht).trans_eq (aPath_det X q t)⟩

theorem jacobian_limit_of_tidal (hK : TidalIdentity K) (hφ : Datum φ)
    (hX : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hlow : ¬ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c ≤ J X t q) :
    Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨Θ,hΘ⟩ := lap_bound hφ.1.1 hφ.1.2.1
  choose H hH using hX.labelFlow hφ.1.2.1 hK
  have hv (q : E) : (vPath X q 0).trace ≤ Θ := by
    rw [initial_vPath hX.1.1]
    exact hΘ _
  have hh := min_det_tendsto hH hT hv (by simpa only [aPath_det] using hlow)
  simpa only [aPath_det] using hh

/-- Section 4.1, with the local Cauchy theory and continuation criterion separated. -/
theorem firstCrossing_of_tidal (hg : IsGreen Γ K) (hK : TidalIdentity K)
    (localExistence : ∀ φ, Datum φ → (times K φ).Nonempty)
    (agreement : ∀ φ, Datum φ → ClassicalAgreement K φ)
    (continuation : ∀ φ, Datum φ → ∀ (T : ℝ) (X : Sheet), 0 < T →
      Classical K φ X (Ico 0 T) → (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c ≤ J X t q) →
      ∃ S ∈ times K φ, T < S) : FirstCrossing K := by
  intro φ hφ
  have hb := boundedTimes_of_tidal hg hK hφ
  obtain ⟨hT,X,hX⟩ := maximal_classical (localExistence φ hφ) hb (agreement φ hφ)
  refine ⟨hb,hT,X,hX,jacobian_limit_of_tidal hK hφ hX hT ?_⟩
  intro hc
  obtain ⟨S,hS,hlt⟩ := continuation φ hφ _ X hT hX hc
  exact (not_lt_of_ge (le_csSup hb hS)) hlt

end ColdSheet.Three
