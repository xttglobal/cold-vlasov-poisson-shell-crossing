/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.ShortWave
import ColdSheet.Three.Density.Phase

/-! # From first-order wave tracking to the density theorem

The amplitude W is written in the undeformed frame. In the paper's
notation W is 2πδ times the inverse deformation applied to D. At one
label its longitudinal component reaches 1 − (log l)⁻². -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace ColdSheet.Three.Density

lemma background_norm {K : Field} {φ : Potential} {X : Sheet} {T t₀ : ℝ}
    (h : Classical K φ X (Ico 0 T)) (ht : t₀ < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc 0 t₀, ∀ q, ‖A X s q‖ ≤ C := by
  have hs : Icc 0 t₀ ⊆ Ico 0 T := Icc_subset_Ico_right ht
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (h.1.continuous_A.mono (prod_mono hs (subset_univ _)))
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro s ht' q
  have hp : Periodic3 (A X s) := (h.1.2.1 _ (hs ht')).1.periodic_deriv
  rw [hp q (rep (proj q)) (proj_rep _).symm]
  exact (hC (s,rep (proj q)) ⟨ht',rep_mem _⟩).trans (le_max_right _ _)

theorem shortWave_of_rank_wave {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    -- Hypothesis: amplification and tracking through the time of the indicated
    -- contrast. Only the deformation error and bounded velocity derivative
    -- at that time are needed from the tracking estimates.
    (htrack : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (X : Sheet) (T t₀ C : ℝ), Classical K φ X (Ico 0 T) ∧ t₀ < T ∧ 0 < C ∧
        ∀ᶠ l : ℕ in atTop, ∃ a ∈ Ioc (0 : ℝ) t₀, ∃ W : ℝ → Field,
          (∀ s ∈ Icc 0 a, ∀ q, ‖W s q‖ ≤ C) ∧
          (∀ p q, |W a p i - W a q i| ≤ C*‖p-q‖) ∧
          (∃ p, W a p i = 1 - 1/(log l)^2) ∧
          ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
            (∀ s ∈ Ico 0 S, s ≤ a → ∀ q v, ‖A X s q
              (v + (cos (freq l * q i) * v i) • W s q) - A Y s q v‖ ≤ 1/(log l)^2 * ‖v‖) ∧
            (a < S → ∀ q, ‖DV Y a q‖ ≤ C)) :
    ShortWave K := by
  apply shortWave_of_early_tracking hg
  intro φ hφ
  obtain ⟨i,hi⟩ := htrack φ hφ
  refine ⟨i,?_⟩
  intro δ hd hu
  obtain ⟨X,T,t₀,C,hX,ht₀,hC,hw⟩ := hi δ hd hu
  obtain ⟨B,hB,hb⟩ := background_norm hX ht₀
  obtain ⟨D,hD,hdet⟩ := BeforeTime.min_quadratic
  let P := max C B
  have hcp : C ≤ P := le_max_left _ _
  have hbp : B ≤ P := le_max_right _ _
  have hP := hC.trans_le hcp
  let R := 1+P*(1+P)
  have hR : 0 < R := by unfold R; positivity
  let M := max C (max R (D*R^2*(1+2*P)))
  have hcm : C ≤ M := le_max_left _ _
  refine ⟨X,T,t₀,hX,ht₀,?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  refine ⟨M,hC.trans_le hcm,?_⟩
  filter_upwards [hw,log_two_scale C he] with l hl hs
  obtain ⟨a,ha,W,hW,hLip,⟨p,hp⟩,hW'⟩ := hl
  obtain ⟨hl',hlog,hsmall,hfrac,hscale⟩ := hs
  refine ⟨a,ha,?_⟩
  intro S Y hY
  obtain ⟨htrack',hv⟩ := hW' S Y hY
  constructor
  · intro s hs hsa q v hvi
    have h := htrack' s hs hsa q v
    rw [hvi,mul_zero,zero_smul,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  intro has
  have hnorm (s) (hs : s ∈ Icc 0 a) (q) : ‖A Y s q‖ ≤ R :=
    wave_norm hP (hfrac.trans (by norm_num)) _ (abs_cos_le_one _) _ _ _
      ((hb s ⟨hs.1,hs.2.trans ha.2⟩ q).trans hbp) ((hW s hs q).trans hcp)
      (htrack' s ⟨hs.1,hs.2.trans_lt has⟩ hs.2 q)
  refine ⟨fun s hs q => (hnorm s hs q).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun q => (hv has q).trans hcm,?_⟩
  obtain ⟨q,hq,hcos⟩ := phase_label hl' p i
  have hphase : |1-W a q i| ≤ 2 * (1/(log l)^2) := by
    have hh := (hLip p q).trans ((mul_le_mul_of_nonneg_left hq hC.le).trans hscale)
    rw [hp] at hh
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,hlog],by linarith only [(abs_le.mp hh).2]⟩
  have hs := htrack' a ⟨ha.1.le,has⟩ le_rfl q
  rw [hcos] at hs
  have hd' := hdet R hR _ (hnorm a (right_mem_Icc.mpr ha.1.le) q)
  have hj := compress_wave hP (by positivity : 0 < D*R^2) hlog hfrac _ _ _
    ((hb a ⟨ha.1.le,ha.2⟩ q).trans hbp) hphase hs hd'
  refine ⟨q,hj.trans ?_⟩
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)

end ColdSheet.Three.Density
