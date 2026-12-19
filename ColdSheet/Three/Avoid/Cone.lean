/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Avoid.Riesz
import ColdSheet.Three.Superposition.Integrable

/-! The Eulerian action bound gives a law on ultrafilters of trial paths.
No topology on the set of controls is needed. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {T : ℝ} {μ : Measure Z} [IsFiniteMeasure μ] {b : Z → Ambient}

abbrev Trial (T : ℝ) := Ultrafilter (ATPath T)
scoped instance trialSpace (T : ℝ) : MeasurableSpace (Trial T) := borel _
scoped instance trialBorel (T : ℝ) : BorelSpace (Trial T) := ⟨rfl⟩

def actionCone (hT : 0 < T) (hb : Integrable b μ) : PointedCone ℝ C(Trial T,ℝ) where
  carrier := {F | ∃ L : Cost, Nice L ∧ ∀ γ u, Driven hT γ u →
    (∫ z, L z (b z) ∂μ) - Action hT L γ u ≤ F (pure γ)}
  zero_mem' := by
    refine ⟨_, Nice.test (fun _ => 0) continuous_const HasCompactSupport.zero, ?_⟩
    intro γ u _
    simp [Action]
  add_mem' := by
    rintro F G ⟨L,hL,h⟩ ⟨K,hK,g⟩
    refine ⟨_,Nice.add hL hK,?_⟩
    intro γ u hγ
    have hf : Measurable (fun t => (t,read hT γ t)) :=
      measurable_id.prodMk (continuous_read _ _).measurable
    have hI : Integrable (fun z => L z (b z)) μ := hL.integrable hb measurable_id
    have hJ : Integrable (fun z => K z (b z)) μ := hK.integrable hb measurable_id
    simp only [Action,Pi.add_apply,integral_add hI hJ,
      integral_add (hL.integrable hγ.1 hf)
      (hK.integrable hγ.1 hf),ContinuousMap.add_apply]
    have he := add_le_add (h γ u hγ) (g γ u hγ)
    unfold Action at he
    linarith only [he]
  smul_mem' := by
    rintro ⟨a,ha⟩ F ⟨L,hL,h⟩
    refine ⟨_,Nice.smul a ha hL,?_⟩
    intro γ u hγ
    change (∫ z, a * L z (b z) ∂μ) - (∫ t in Icc 0 T, a * L (t,read hT γ t) (u t)) ≤ a * F (pure γ)
    rw [integral_const_mul,integral_const_mul,← mul_sub]
    exact mul_le_mul_of_nonneg_left (h _ _ hγ) ha

def LawBound (hT : 0 < T) (μ : Measure Z) (b : Z → Ambient) (π : Measure (Trial T)) :=
  ∀ L : Cost, Nice L → ∀ F : C(Trial T,ℝ),
    (∀ γ u, Driven hT γ u → F (pure γ) ≤ Action hT L γ u) →
      (∫ x, F x ∂π) ≤ ∫ z, L z (b z) ∂μ

theorem trial_law (hT : 0 < T) (hb : Integrable b μ) (hd : Dual hT μ b) :
    ∃ π : Measure (Trial T), IsProbabilityMeasure π ∧ LawBound hT μ b π := by
  have hnn (F : C(Trial T,ℝ)) (hnn : 0 ≤ F) : F ∈ actionCone hT hb := by
    refine ⟨_, Nice.test (fun _ => 0) continuous_const HasCompactSupport.zero, ?_⟩
    intro γ u _
    simpa [Action] using show 0 ≤ F (pure γ) from hnn _
  have hc (a : ℝ) (ha : a • (1:C(Trial T,ℝ)) ∈ actionCone hT hb) : 0 ≤ a := by
    obtain ⟨L,hL,h⟩ := ha
    have H := hd L hL ((∫ z, L z (b z) ∂μ)-a) (fun γ u hγ => by
      have he : (∫ z, L z (b z) ∂μ) - Action hT L γ u ≤ a := by simpa using h γ u hγ
      exact sub_le_comm.mp he)
    linarith only [H]
  obtain ⟨π,hπ,hpos⟩ := cone_probability (actionCone hT hb) hnn hc
  refine ⟨π,hπ,?_⟩
  intro L hL F hf
  let c := ∫ z, L z (b z) ∂μ
  have hh : ContinuousMap.const (Trial T) c - F ∈ actionCone hT hb :=
    ⟨L,hL,fun γ u hγ => sub_le_sub_left (hf γ u hγ) _⟩
  have h := hpos _ hh
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,
    integral_sub (integrable_const _) (F.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), integral_const,probReal_univ,one_smul,sub_nonneg] at h
  exact h

end ColdSheet.Three.Weak.SP
