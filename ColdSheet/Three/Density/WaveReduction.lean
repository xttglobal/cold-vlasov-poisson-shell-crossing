/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WaveTerminal

/-! # Short waves from tracking at one compressed label and a density gradient bound -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ColdSheet.Three.Density

theorem shortWave_of_compression {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    -- Hypothesis: Sections 11.1–11.3, transverse tracking and a compressed label
    -- at the chosen time. The last clause is the Section 11.4 energy bound
    -- on the density gradient while the deformation has small displacement.
    (htrack : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (X : Sheet) (T t₀ : ℝ), Classical K φ X (Ico 0 T) ∧ t₀ < T ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ M : ℝ, 0 < M ∧ ∀ᶠ l : ℕ in atTop,
        ∃ a ∈ Ioc (0 : ℝ) t₀, ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
          (∀ s ∈ Ico 0 S, s ≤ a → ∀ q (v : E), v i = 0 →
            ‖A X s q v - A Y s q v‖ ≤ e * ‖v‖) ∧
          (a < S → (∀ q, ‖A Y a q‖ ≤ M ∧ ‖DV Y a q‖ ≤ M) ∧
            (∃ q, J Y a q ≤ M / (log l)^2 ∧ deriv (fun t => J Y t q) a ≤ -(1/M)) ∧
            ∀ t ∈ Ico a S, (∀ s ∈ Icc a t, ∀ q, ‖A Y s q - A Y a q‖ ≤ e) →
              ∀ s ∈ Ico a t, ∀ z, ‖fderiv ℝ (rho (Y.x s)) z‖ ≤
                exp (M*(log l + log (t-a) - log (t-s))))) :
    ShortWave K := by
  apply shortWave_of_eventual_rank
  intro φ hφ
  obtain ⟨i,hi⟩ := htrack φ hφ
  refine ⟨i,?_⟩
  intro δ hd hu
  obtain ⟨X,T,t₀,hX,ht₀,h⟩ := hi δ hd hu
  obtain ⟨c,hc,hc'⟩ := compact_lower hX ht₀ hX.1.continuous_A
  obtain ⟨e,⟨M,hm,htrack'⟩,he,hsmall⟩ :=
    (h.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < c / 4 by linarith))))).exists
  change 0 < e at he
  change e < c / 4 at hsmall
  obtain ⟨κ,hκ,hdet⟩ := prefix_det (tidalIdentity hg)
    (add_pos_of_nonneg_of_pos (le_max_left 0 t₀) zero_lt_one)
    (add_nonneg (seminorm_nonneg (u₀ φ)) (mul_nonneg waveC_pos.le hd.le)) he
  obtain ⟨C,hC,hCM,hterm⟩ := terminal_from_density hg hm hκ he
  filter_upwards [htrack',log_small hC he,large_log M,eventually_datum hφ i δ,
    eventually_gt_atTop (0:ℕ)] with l hl hls hlarge hw hl'
  obtain ⟨a,ha,hL⟩ := hl
  refine ⟨e,1,he,zero_lt_one,?_⟩
  intro S Y hY t ht q _
  obtain ⟨hearly,hlate⟩ := hL S Y hY
  have hσ (s : ℝ) (hs : s ∈ Ico 0 S) (hs' : s ≤ a) (p : E) : c - e ≤ σ₂ (A Y s p) :=
    sigma_plane _ (A X s p) (EuclideanSpace.projₗ i : E →ₗ[ℝ] ℝ)
      (fun v _ => hc' s ⟨hs.1,hs'.trans ha.2⟩ p v) (hearly s hs hs' p)
  rcases le_total t a with hta | hta
  · exact le_trans (by linarith) (hσ t ht hta q)
  have has := hta.trans_lt ht.2
  obtain ⟨hb,⟨p,hj,hj'⟩,hρ⟩ := hlate has
  have hlog : 0 < log l := zero_lt_one.trans_le hlarge.1
  have ht' := horizon_of_label hg hY hw.1.2.1 ⟨ha.1,has⟩ hm hlog hlarge.2.1 p hj hj'
  have hT : S ≤ max 0 t₀ + 1 := by
    have hd := ht'.trans_le ((div_le_one (sq_pos_of_pos hlog)).mpr hlarge.2.2)
    linarith only [hd,ha.2,le_max_right (0:ℝ) t₀]
  have htime := ht'.le.trans (div_le_div_of_nonneg_right hCM (sq_nonneg _))
  have hr (s : ℝ) (p : E) (h : ‖A Y s p - A Y a p‖ ≤ e) : e ≤ σ₂ (A Y s p) := by
    have hw := sigma_sub_norm (A Y s p) (A Y a p)
    rw [norm_sub_rev] at hw
    linarith only [hsmall,he,h,hw,hσ a ⟨ha.1.le,has⟩ le_rfl p]
  apply hr t q
  refine (hterm hY ha.1 hlarge.1 hls.2 htime hb ?_ t ⟨hta,ht.2⟩ q).le
  intro u hu' hn s hs
  have hjac := hdet hY hw.1.2.1 hu'.2.le (hu'.2.le.trans hT)
    (wave_initial_norm hφ hw hY.1.1 hd hl') (fun v hv z => by
      rcases le_total v a with hva|hva
      · exact le_trans (by linarith only [he,hsmall]) (hσ v ⟨hv.1,hv.2.trans hu'.2⟩ hva z)
      · exact hr v z (hn v ⟨hva,hv.2.le⟩ z)) s ⟨ha.1.le.trans hs.1,hs.2⟩
  exact ⟨hjac.1,hjac.2,hρ u hu' hn s hs⟩

end ColdSheet.Three.Density
