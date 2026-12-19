/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Approximation
import ColdSheet.Three.Density.LogForce

/-! # From transverse wave tracking to Theorem B's short-wave assertion

Only the two transverse columns of the tracked derivative are used. The
longitudinal column is unrestricted. After the tracking interval the force
bound is needed only while the deformation is close to its initial value.
-/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ColdSheet.Three.Density

lemma log_small {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, 0 ≤ log l ∧ C * ((C / (log l)^2) * (log l + 2)) < ε := by
  have ht : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop 2),
    ht.eventually (eventually_gt_atTop (2*C^2 / ε))] with l hl hl'
  have hlog : 0 < log l := by linarith
  refine ⟨hlog.le, ?_⟩
  calc
    _ ≤ C * ((C / (log l)^2) * (2 * log l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith) (div_nonneg hc.le (sq_nonneg _))) hc.le
    _ = 2*C^2 / log l := by field_simp
    _ < ε := (div_lt_iff₀ hlog).mpr ((div_lt_iff₀ he).mp hl' |>.trans_eq (mul_comm _ _))

theorem terminal_small {K : Field} {φ : Potential} {Y : Sheet} {T a C L ε : ℝ}
    (hY : Classical K φ Y (Ico 0 T)) (ha : 0 < a) (hc : 0 < C) (he : 0 < ε)
    (hl : 0 ≤ L) (hs : C * ((C / L^2) * (L + 2)) < ε)
    (hh : T-a ≤ C / L^2)
    (h₀ : ∀ q, ‖DV Y a q‖ ≤ C)
    (hforce : ∀ t ∈ Ico a T,
      (∀ s ∈ Icc a t, ∀ q, ‖A Y s q - A Y a q‖ ≤ ε) →
      ∀ q, (T-t) * ‖fderiv ℝ (F K (Y.x t)) q‖ ≤ C * (L + log (T-a) - log (T-t))) :
    ∀ t ∈ Ico a T, ∀ q, ‖A Y t q - A Y a q‖ < ε := by
  apply deformation_bootstrap hY ha.le he
  intro t ht h q
  have hf (s : ℝ) (hu : s ∈ Icc a t) :=
    hforce s ⟨hu.1,hu.2.trans_lt ht.2⟩
      (fun v hv => h v ⟨hv.1,hv.2.trans hu.2⟩) q
  exact (deformation_log_bound hY ha ht hc.le hl q (h₀ q) hf).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh (by linarith)) hc.le) hs)

/-- The two dynamical estimates needed from Sections 11.1–11.4.
Hypothesis: the construction and tracking of the wave in the two transverse
columns, and the length and tidal bounds for the ensuing classical interval. -/
theorem shortWave_of_tracking {K : Field}
    (htrack : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (X : Sheet) (T t₀ : ℝ), Classical K φ X (Ico 0 T) ∧ t₀ < T ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop,
        ∃ a ∈ Ioc (0 : ℝ) t₀, ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
          (∀ t ∈ Ico 0 S, t ≤ a → ∀ q (v : E), v i = 0 →
            ‖A X t q v - A Y t q v‖ ≤ ε * ‖v‖) ∧
          (a < S → S-a ≤ C / (log l)^2 ∧ (∀ q, ‖DV Y a q‖ ≤ C) ∧
            ∀ t ∈ Ico a S, (∀ s ∈ Icc a t, ∀ q, ‖A Y s q - A Y a q‖ ≤ ε) →
              ∀ q, (S-t) * ‖fderiv ℝ (F K (Y.x t)) q‖ ≤
                C * (log l + log (S-a) - log (S-t)))) :
    ShortWave K := by
  apply shortWave_of_eventual_rank
  intro φ hφ
  obtain ⟨i,hi⟩ := htrack φ hφ
  refine ⟨i,?_⟩
  intro δ hd hu
  obtain ⟨X,T,t₀,hX,ht₀,h⟩ := hi δ hd hu
  obtain ⟨c,hc,hc'⟩ := compact_lower hX ht₀ hX.1.continuous_A
  obtain ⟨ε,⟨C,hC,hC'⟩,hε,hsmall⟩ :=
    (h.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < c / 4 by linarith))))).exists
  change 0 < ε at hε
  change ε < c / 4 at hsmall
  filter_upwards [hC', log_small hC hε] with l hL hl
  obtain ⟨a,ha,hL⟩ := hL
  refine ⟨ε,1,hε,zero_lt_one,?_⟩
  intro S Y hY t ht q _
  obtain ⟨hearly,hlate⟩ := hL S Y hY
  have hσ (s : ℝ) (hs : s ∈ Ico 0 S) (hs' : s ≤ a) : c - ε ≤ σ₂ (A Y s q) :=
    sigma_plane _ (A X s q) (EuclideanSpace.projₗ i : E →ₗ[ℝ] ℝ)
      (fun v _ => hc' s ⟨hs.1,hs'.trans ha.2⟩ q v) (hearly s hs hs' q)
  rcases le_total t a with hta | hta
  · exact le_trans (by linarith) (hσ t ht hta)
  · have has := hta.trans_lt ht.2
    obtain ⟨hh,h₀,hf⟩ := hlate has
    have hb := terminal_small hY ha.1 hC hε hl.1 hl.2 hh h₀ hf t ⟨hta,ht.2⟩ q
    have hw := sigma_sub_norm (A Y t q) (A Y a q)
    rw [norm_sub_rev] at hw
    linarith only [hsmall,hε,hb,hw,hσ a ⟨ha.1.le,has⟩ le_rfl]

end ColdSheet.Three.Density
