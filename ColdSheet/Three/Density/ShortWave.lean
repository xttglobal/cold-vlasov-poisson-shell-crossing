/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WavePrefix

/-! # Short waves from a bound up to the first compressed label

Stop the bootstrap at twice the time the Jacobian floor permits.
If the sheet were still classical then, the floor at the compressed
label would contradict its measured value. No time derivative of the
Jacobian or lower bound on the rate of compression is needed. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ColdSheet.Three.Density

theorem shortWave_of_early_tracking {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    -- Hypothesis: Sections 11.1–11.3, transverse tracking and a compressed label
    -- at the chosen time. No assumptions concern later times.
    (htrack : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (X : Sheet) (T t₀ : ℝ), Classical K φ X (Ico 0 T) ∧ t₀ < T ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ M : ℝ, 0 < M ∧ ∀ᶠ l : ℕ in atTop,
        ∃ a ∈ Ioc (0 : ℝ) t₀, ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
          (∀ s ∈ Ico 0 S, s ≤ a → ∀ q (v : E), v i = 0 →
            ‖A X s q v - A Y s q v‖ ≤ e * ‖v‖) ∧
          (a < S → (∀ s ∈ Icc 0 a, ∀ q, ‖A Y s q‖ ≤ M) ∧
            (∀ q, ‖DV Y a q‖ ≤ M) ∧
            ∃ q, J Y a q ≤ M / (log l)^2)) :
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
  have hU := add_pos_of_nonneg_of_pos (le_max_left 0 t₀) zero_lt_one
  let D := 2*M/κ
  have hD : 0 < D := by unfold D; positivity
  have hlarge : ∀ᶠ l : ℕ in atTop, 0 < log l ∧ D ≤ (log l)^2 := by
    have ht : Tendsto (fun l : ℕ => log l) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hs := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
    exact (ht.eventually (eventually_gt_atTop 0)).and (hs.eventually (eventually_ge_atTop D))
  filter_upwards [htrack',wave_tail hg hφ i hd hU hm hκ he hD,hlarge,eventually_datum hφ i δ,
    eventually_gt_atTop (0:ℕ)] with l hl htail hlarge hw hl'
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
  obtain ⟨hb,hv,p,hj⟩ := hlate has
  have hlog := sq_pos_of_pos hlarge.1
  let R := min S (a+D/(log l)^2)
  have hRa : a < R := lt_min has (lt_add_of_pos_right _ (div_pos hD hlog))
  have hRS : R ≤ S := min_le_left _ _
  have htime : R-a ≤ D/(log l)^2 := sub_le_iff_le_add'.mpr (min_le_right _ _)
  have hR : R ≤ max 0 t₀ + 1 := by
    have hd' := htime.trans ((div_le_one hlog).mpr hlarge.2)
    linarith only [hd',ha.2,le_max_right (0:ℝ) t₀]
  have hr (s : ℝ) (q : E) (h : ‖A Y s q - A Y a q‖ ≤ e) : e ≤ σ₂ (A Y s q) := by
    have hw' := sigma_sub_norm (A Y s q) (A Y a q)
    rw [norm_sub_rev] at hw'
    linarith only [hsmall,he,h,hw',hσ a ⟨ha.1.le,has⟩ le_rfl q]
  have hsmall' (s) (hs : s ∈ Ico 0 S) (hs' : s ≤ a) (z) : e ≤ σ₂ (A Y s z) :=
    le_trans (by linarith only [he,hsmall]) (hσ s hs hs' z)
  have hv' := wave_initial_norm hφ hw hY.1.1 hd hl'
  have hnear : ∀ u ∈ Ico a R, ∀ z, ‖A Y u z - A Y a z‖ < e := by
    refine htail (classical_prefix hY hRS) ha.1 hR htime hv ?_
    intro u hu' hn s hs z
    have hjac := hdet hY hw.1.2.1 (hu'.2.le.trans hRS) (hu'.2.le.trans hR) hv' (fun v hv z => by
      rcases le_total v a with hva|hva
      · exact hsmall' v ⟨hv.1,hv.2.trans_le (hu'.2.le.trans hRS)⟩ hva z
      · exact hr v z (hn v ⟨hva,hv.2.le⟩ z)) s hs
    refine ⟨?_,hjac.2 z⟩
    rcases le_total s a with hsa|hsa
    · exact (hb s ⟨hs.1,hsa⟩ z).trans (le_add_of_nonneg_right he.le)
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (hn s ⟨hsa,hs.2.le⟩ z) (hb a (right_mem_Icc.mpr ha.1.le) z))
  have hfloor := (hdet hY hw.1.2.1 hRS hR hv' (fun s hs z => by
    rcases le_total s a with hsa|hsa
    · exact hsmall' s ⟨hs.1,hs.2.trans_le hRS⟩ hsa z
    · exact hr s z (hnear s ⟨hsa,hs.2⟩ z).le) a ⟨ha.1.le,hRa⟩).2 p
  have hfinal : S ≤ R := by
    by_contra! hlt
    have heq : R = a + D/(log l)^2 :=
      min_eq_right ((min_lt_iff.mp hlt).resolve_left (lt_irrefl _)).le
    rw [heq,add_sub_cancel_left,← mul_div_assoc,show κ*D = 2*M by unfold D; field_simp] at hfloor
    exact (not_le_of_gt (div_lt_div_of_pos_right (by linarith only [hm] : M < 2*M) hlog))
      (hfloor.trans hj)
  exact hr t q (hnear t ⟨hta,ht.2.trans_le hfinal⟩ q).le

end ColdSheet.Three.Density
