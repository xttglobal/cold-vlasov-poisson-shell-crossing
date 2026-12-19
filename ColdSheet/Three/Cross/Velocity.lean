/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.RelativeIntegral

/-! # Velocity increment of a constituent sheet, including zero softening -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
variable {w : Window} {t D ε a b d C M : ℝ} {Y : Sheet} {p q : E}
  {K : Field} {Γ χ : Potential}

lemma component_velocity (hr : Regularity Y (w.interval t))
    (he : SheetEq K Y (w.interval t)) (hab : Icc a b ⊆ w.interval t)
    (hle : a ≤ b) (p : E)
    (hi : Integrable (fun z => K (Sheet.separation Y p z)) (Sheet.windowMeasure (Icc a b))) :
    (∫ z, K (Sheet.separation Y p z) ∂Sheet.windowMeasure (Icc a b)) = Y.v b p - Y.v a p := by
  have hfi : IntegrableOn (fun s => F K (Y.x s) p) (Icc a b) := hi.integral_prod_left
  rw [Sheet.windowMeasure,integral_prod _ hi]
  change (∫ s in Icc a b, F K (Y.x s) p) = _
  ext i
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ s in Icc a b, F K (Y.x s) p) = L (Y.v b p - Y.v a p)
  rw [← L.integral_comp_comm hfi,map_sub]
  obtain ⟨A,hA,hv⟩ := hr.2.2.2
  have hl : LipschitzOnWith ⟨A,hA⟩ (fun z => Y.v z p) (uIcc a b) := by
    rw [uIcc_of_le hle]
    refine LipschitzOnWith.of_dist_le_mul fun z hz r hr => ?_
    rw [dist_eq_norm,Real.dist_eq]
    change _ ≤ A * |z-r|
    simpa only [td_self,add_zero] using hv z (hab hz) r (hab hr) p p
  have h := (L.lipschitz.comp_lipschitzOnWith hl).absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hle,restrict_Ioc_eq_restrict_Icc] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hab (he p)] with s hs
  exact (L.hasFDerivAt.comp_hasDerivAt s hs.2).deriv.symm

lemma component_integrable (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hD : 0 < D) (hr : Regularity Y (w.interval t)) (hc : BallCount Y (w.interval t) D)
    (hab : Icc a b ⊆ w.interval t) (ht : w.start ≤ t) (p : E)
    (he : ε ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => softened K χ ε (Sheet.separation Y p z)) (Sheet.windowMeasure (Icc a b)) := by
  have hm : Sheet.windowMeasure (Icc a b) ≤ Sheet.windowMeasure (w.interval t) :=
    Measure.prod_mono (Measure.restrict_mono hab le_rfl) le_rfl
  apply Integrable.mono_measure _ hm
  have hs := softBounds hg hχ
  rcases he.1.eq_or_lt with hz|hz
  · subst ε
    rw [show softened K χ 0 = K by simp [softened]]
    obtain ⟨C,hC,hbound⟩ := Sheet.softened_majorant hg hχ hs
    apply ((Sheet.invSq_of_count ht hD.le hr hc p).const_mul C).mono'
    · rw [Sheet.window_restrict]
      exact (hg.measurable.comp_aemeasurable
        ((Sheet.continuous_separation hr p).aemeasurable
          (measurableSet_Icc.prod isCompact_cube.measurableSet))).aestronglyMeasurable
    · exact Eventually.of_forall fun z => le_of_tendsto (Sheet.softened_converges hg hχ _).norm
        (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) (fun _ he => hbound _ he _))
  rw [Sheet.window_restrict]
  exact ((hs.1 ε hz).continuous.comp_continuousOn (Sheet.continuous_separation hr p)).integrableOn_compact
    (isCompact_Icc.prod isCompact_cube)

lemma constituent_approach (hg : IsGreen Γ K) (hχ : Mollifier χ) (hD : 0 < D) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (w : Window) (t : ℝ) (Y : Sheet),
    Regularity Y (w.interval t) → BallCount Y (w.interval t) D → w.start ≤ t →
    ∀ a b : ℝ, Icc a b ⊆ w.interval t → a ≤ b → ∀ d ∈ Ioc (0:ℝ) 1, ∀ p q,
    (∀ s ∈ Icc a b, td (Y.x s p) (Y.x s q) ≤ M*d) →
    ∀ ε ∈ Icc (0:ℝ) 1, SheetEq (softened K χ ε) Y (w.interval t) →
    ‖(Y.v a p - Y.v a q) - (Y.v b p - Y.v b q)‖ ≤ A * d * (1-Real.log d)^2 := by
  obtain ⟨A,hA,hs⟩ := soft_approach hg hχ hD hM
  refine ⟨A,hA,?_⟩
  intro w t Y hr hc ht a b hab hle d hd p q hclose ε he heq
  have hint {e : ℝ} := component_integrable (ε:=e) hg hχ hD hr hc hab ht
  have hb (e : ℝ) (he' : e ∈ Ioc (0:ℝ) 1) := hs w t Y hr hc a b hab d hd p q hclose e he'
  rw [norm_sub_rev,sub_sub_sub_comm,← component_velocity hr heq hab hle p (hint p he),
    ← component_velocity hr heq hab hle q (hint q he)]
  have hsub (e : ℝ) (he' : e ∈ Ioc (0:ℝ) 1) :
      ‖(∫ z, softened K χ e (Sheet.separation Y p z) ∂Sheet.windowMeasure (Icc a b)) -
       (∫ z, softened K χ e (Sheet.separation Y q z) ∂Sheet.windowMeasure (Icc a b))‖ ≤
        A * d * (1-Real.log d)^2 := by
    rw [← integral_sub (hint p (Ioc_subset_Icc_self he')) (hint q (Ioc_subset_Icc_self he'))]
    exact hb e he'
  rcases he.1.eq_or_lt with he₀|he₀
  · subst ε
    rw [show softened K χ 0 = K by simp [softened]]
    have hl := approach_limit hg hχ hD hr hc hab ht
    exact le_of_tendsto ((hl p).sub (hl q)).norm (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hsub)
  exact hsub ε ⟨he₀,he.2⟩

end ColdSheet.Three.Geometry
