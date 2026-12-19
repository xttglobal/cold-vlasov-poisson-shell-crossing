/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.StaticField

/-! # Freezing the displacement velocity inside the signed term -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

variable {K : Field} {Γ : Potential} {X : Sheet} {T a t L s σ : ℝ} {γ η : Trajectory}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem offset_primitive (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (ht : t ≤ T)
    (hγ : Agree X a γ ∧ ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos γ) (vel γ u) (Icc 0 T) u)
    (hs : s ∈ Icc a t) :
    (∫ σ in Icc a s, instant X a t σ γ) = offset X T s γ := by
  have hsub := Icc_subset_Icc ha ht
  let u := fun v => pos γ v - X.x v (label γ)
  have hd : ∀ v ∈ Icc a t, HasDerivWithinAt u (gap X v γ) (Icc a t) v := by
    intro v hv
    exact ((hγ.2 v (hsub hv)).sub ((hr.1 v (hsub hv)).2.2 (label γ))).mono hsub
  have hcont := (continuous_gap hr.2.2.2 γ).mono hsub
  have hsg : Icc a s ⊆ Icc a t := Icc_subset_Icc_right hs.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((HasDerivWithinAt.continuousOn hd).mono hsg)
    (fun v hv => (hd v (hsg (Ioo_subset_Icc_self hv))).hasDerivAt
      (Icc_mem_nhds hv.1 (hv.2.trans_le hs.2)))
    ((hcont.mono hsg).intervalIntegrable_of_Icc hs.1)
  have hz : u a = 0 := sub_eq_zero.mpr hγ.1.1
  rw [hz,sub_zero,intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc] at he
  rw [offset,refPos,clamp_eq (hsub hs)]
  refine Eq.trans ?_ he
  exact setIntegral_congr_fun measurableSet_Icc fun σ hσ => congrFun (instant_eq X (hsg hσ)) γ

private theorem instant_linear (K : Field) (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a)
    (ht : t ≤ T) (hs : s ∈ Icc a t) (z : E) (r : ℝ)
    (hγ : Agree X a γ ∧ ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos γ) (vel γ u) (Icc 0 T) u) :
    IntegrableOn (fun σ => linear K z r (instant X a t σ γ)) (Icc a s) ∧
    (∫ σ in Icc a s, linear K z r (instant X a t σ γ)) = linear K z r (offset X T s γ) := by
  have hcont : Continuous (fun σ => instant X a t σ γ) :=
    (continuous_gap hr.2.2.2 γ).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      (fun _ => Icc_subset_Icc ha ht ⟨le_max_left _ _,max_le (hs.1.trans hs.2) (min_le_right _ _)⟩)
  by_cases h : 8*r < td z 0
  · simp only [linear,if_pos h]
    refine ⟨((fderiv ℝ K z).continuous.comp hcont).continuousOn.integrableOn_Icc,?_⟩
    rw [(fderiv ℝ K z).integral_comp_comm hcont.continuousOn.integrableOn_Icc,
      offset_primitive hr ha ht hγ hs]
  simp only [linear,if_neg h]
  constructor
  · exact integrable_const _
  · simp

theorem frozen_pair_integral (K : Field) (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a)
    (ht : t ≤ T) (hs : s ∈ Icc a t) (L : ℝ)
    (hγ : Agree X a γ ∧ ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos γ) (vel γ u) (Icc 0 T) u)
    (hη : Agree X a η ∧ ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos η) (vel η u) (Icc 0 T) u) :
    (∫ σ in Icc a t, frozen K X T (radius X a t L) (instant X a t σ) σ s γ η) =
      signedPair K X T a t L s γ η := by
  let z := refPair X T s γ η
  let r := radius X a t L
  let F := fun σ => linear K z (r γ) (instant X a t σ γ) - linear K z (r η) (instant X a t σ η)
  have he (σ : ℝ) : frozen K X T r (instant X a t σ) σ s γ η = (Iic s).indicator F σ := by
    simp only [frozen,indicator,mem_Iic,F,z]
  have hI : Icc a t ∩ Iic s = Icc a s := by
    ext x
    simp only [mem_inter_iff,mem_Icc,mem_Iic]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hs.2⟩,h.2⟩⟩
  obtain ⟨hi,hi'⟩ := instant_linear K hr ha ht hs z (r γ) hγ
  obtain ⟨hj,hj'⟩ := instant_linear K hr ha ht hs z (r η) hη
  change (∫ σ in Icc a t, frozen K X T r (instant X a t σ) σ s γ η) = _
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Iic,hI]
  exact (integral_sub hi hj).trans (congrArg₂ (·-·) hi' hj')

theorem field_identity (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (ht : t ≤ T) (h₂ : MemLp (running X a t) 2 μ) (L : ℝ)
    (hgood : ∀ᵐ η ∂μ, Agree X a η ∧
      ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos η) (vel η u) (Icc 0 T) u)
    (hγ : Agree X a γ ∧ ∀ u ∈ Icc 0 T, HasDerivWithinAt (pos γ) (vel γ u) (Icc 0 T) u)
    (hs : s ∈ Icc a t) : signedField K X μ T a t L s γ =
      ∫ σ in Icc a t, testField K X μ T a t L σ s γ := by
  refine Eq.trans ?_ (integral_integral_swap (integrable_frozen hg hr ha
    (hs.1.trans hs.2) ht h₂ L s γ)).symm
  exact integral_congr_ae (hgood.mono fun _ hη =>
    (frozen_pair_integral K hr ha ht hs L hγ hη).symm)

end ColdSheet.Three.Weak
