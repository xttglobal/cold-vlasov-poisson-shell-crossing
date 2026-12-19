/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Cone
import Mathlib.Topology.Algebra.Indicator

/-! Control an event by detecting it with a running cost. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {T : ℝ} {hT : 0 < T} {μ : Measure Z} [IsFiniteMeasure μ] {b : Z → Ambient}
  {π : Measure (Trial T)} [IsProbabilityMeasure π]

theorem LawBound.ae_property (h : LawBound hT μ b π) (P : Trial T → Prop)
    {a : ℝ} (ha : 0 < a)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ (L : Cost) (d : ℝ) (A : Set (ATPath T)),
      Nice L ∧ (∫ z, L z (b z) ∂μ) + d ≤ ε ∧
      (∀ γ u, Driven hT γ u → 0 ≤ Action hT L γ u + d ∧
        (γ ∉ A → a ≤ Action hT L γ u + d)) ∧
      ∀ U : Trial T, A ∈ U → P U) :
    ∀ᵐ U : Trial T ∂π, P U := by
  let B := {U : Trial T | ¬ P U}
  have h0 : π.real B * a ≤ 0 := by
    by_contra! hp
    obtain ⟨L,d,A,hL,hi,hact,hgood⟩ := hh _ (half_pos hp)
    let D := {U : Trial T | Aᶜ ∈ U}
    have hD : IsClopen D := ⟨ultrafilter_isClosed_basic _,ultrafilter_isOpen_basic _⟩
    let F : C(Trial T,ℝ) := ⟨D.indicator (fun _ => a), hD.continuous_indicator continuous_const⟩
    have hf (γ : ATPath T) (u) (hγ : Driven hT γ u) :
        (F - ContinuousMap.const (Trial T) d) (pure γ) ≤ Action hT L γ u := by
      change D.indicator (fun _ => a) (pure γ) - d ≤ _
      rw [sub_le_iff_le_add]
      by_cases hγ' : γ ∈ A
      · rw [indicator_of_notMem (show (pure γ : Trial T) ∉ D from not_not.mpr hγ')]
        exact (hact γ u hγ).1
      · rw [indicator_of_mem (show (pure γ : Trial T) ∈ D from hγ')]
        exact (hact γ u hγ).2 hγ'
    have htest := h L hL _ hf
    change (∫ U, F U - d ∂π) ≤ _ at htest
    have hin : Integrable F π := F.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hin (integrable_const _),integral_const,probReal_univ,one_smul,
      sub_le_iff_le_add] at htest
    have he : (∫ U, F U ∂π) = π.real D * a := by
      exact integral_indicator_const a hD.2.measurableSet
    have hsub : B ⊆ D := fun U hu => Ultrafilter.compl_mem_iff_notMem.mpr
      (fun hA => hu (hgood U hA))
    exact (half_lt_self hp).not_ge ((mul_le_mul_of_nonneg_right (measureReal_mono hsub) ha.le).trans
      (he.ge.trans (htest.trans hi)))
  exact (measureReal_eq_zero_iff (measure_ne_top π B)).mp
    (le_antisymm (nonpos_of_mul_nonpos_left h0 ha) measureReal_nonneg)

private lemma visit_action (hT : 0 < T) {f : Z → ℝ} (hf : Continuous f) (hle : ∀ z, f z ≤ 1)
    (M : ℝ) (hM : ∀ z ∈ tsupport f, ‖z.2‖ ≤ M) :
    ∀ γ u, Driven hT γ u → 0 ≤ Action hT (fun z _ => (-f) z) γ u + T ∧
      (γ ∉ {η : ATPath T | ∃ t ∈ Icc (0:ℝ) T, ‖read hT η t‖ ≤ M} →
        T ≤ Action hT (fun z _ => (-f) z) γ u + T) := by
  intro γ u hγ
  let G := fun t => f (t,read hT γ t)
  have hg' : Continuous G := hf.comp (continuous_id.prodMk (continuous_read _ _))
  have he' : Action hT (fun z _ => -f z) γ u = -(∫ t in Icc 0 T, G t) := integral_neg _
  rw [show Action hT (fun z _ => (-f) z) γ u = _ from he']
  constructor
  · have h1 : (∫ t in Icc 0 T, G t) ≤ ∫ _ in Icc (0:ℝ) T, (1:ℝ) :=
      setIntegral_mono_on hg'.integrableOn_Icc (integrable_const (1:ℝ))
      measurableSet_Icc (fun t _ => show G t ≤ 1 from hle _)
    rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc_of_le hT.le,sub_zero] at h1
    exact sub_nonneg.mpr h1 |>.trans_eq (by ring)
  · intro hnot
    have hz : EqOn G (fun _ => (0:ℝ)) (Icc 0 T) := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport (f := f) (x := (t,read hT γ t))
      intro hm
      exact hnot ⟨t,ht,hM _ hm⟩
    rw [setIntegral_congr_fun measurableSet_Icc hz,integral_zero,neg_zero,zero_add]

/-- At some time the trial path visits a fixed bounded region. -/
theorem LawBound.ae_visit (h : LawBound hT μ b π) (hμ : μ.real univ = T) :
    ∀ᵐ U : Trial T ∂π, ∃ M : ℝ, ∀ᶠ γ in (U : Filter (ATPath T)), ∃ t ∈ Icc (0:ℝ) T, ‖read hT γ t‖ ≤ M := by
  apply h.ae_property _ hT
  intro ε hε
  obtain ⟨g,hs,he,hg,hi⟩ := (integrable_const (μ := μ) (1:ℝ)).exists_hasCompactSupport_integral_sub_le hε
  let f := fun z => min (g z) 1
  have hf : Continuous f := hg.min continuous_const
  have hsf : HasCompactSupport f := hs.mono (by
    intro z hz
    contrapose! hz
    simp only [mem_support,not_ne_iff] at hz ⊢
    simp [f,hz])
  have hi' := hf.integrable_of_hasCompactSupport (μ := μ) hsf
  have hle : (∫ z, 1-f z ∂μ) ≤ ε := by
    refine (integral_mono ((integrable_const _).sub hi') (((integrable_const _).sub hi).norm)
        (fun z => ?_)).trans he
    change 1 - min (g z) 1 ≤ ‖(1:ℝ)-g z‖
    rcases le_total (g z) 1 with hz|hz
    · rw [min_eq_left hz,Real.norm_eq_abs]
      exact le_abs_self _
    · rw [min_eq_right hz,sub_self]
      exact norm_nonneg _
  rw [integral_sub (integrable_const _) hi',integral_const,smul_eq_mul,mul_one,hμ] at hle
  obtain ⟨M,hM⟩ := hsf.isCompact.exists_bound_of_continuousOn
    (continuous_snd.continuousOn : ContinuousOn Prod.snd (tsupport f))
  let A := {γ : ATPath T | ∃ t ∈ Icc (0:ℝ) T, ‖read hT γ t‖ ≤ M}
  refine ⟨_,T,A,Nice.test (-f) hf.neg hsf.neg,?_,?_,fun _ hA => ⟨M,hA⟩⟩
  · simp only [Pi.neg_apply,integral_neg]
    linarith only [hle]
  exact visit_action hT hf (fun z => min_le_right _ _) M hM

end ColdSheet.Three.Weak.SP
