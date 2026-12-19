/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Estimates

/-! # The time-independent test vector in the signed estimate -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def frozen (K : Field) (X : Sheet) (T : ℝ) (r : Trajectory → ℝ)
    (u : Trajectory → E) (σ s : ℝ) (γ η : Trajectory) : E :=
  if σ ≤ s then
    linear K (refPair X T s γ η) (r γ) (u γ) - linear K (refPair X T s γ η) (r η) (u η)
  else 0

def frozenField (K : Field) (X : Sheet) (μ : Measure Trajectory) (T : ℝ)
    (r : Trajectory → ℝ) (u : Trajectory → E) (σ s : ℝ) (γ : Trajectory) : E :=
  ∫ η, frozen K X T r u σ s γ η ∂μ

def frozenPeak (K : Field) (X : Sheet) (μ : Measure Trajectory) (T a t : ℝ)
    (r : Trajectory → ℝ) (u : Trajectory → E) (σ : ℝ) (γ : Trajectory) : ℝ≥0∞ :=
  ⨆ v : Icc a t, ‖∫ s in Icc a v.val, frozenField K X μ T r u σ s γ‖ₑ

/-- The signed maximal operator with arbitrary test vector and variable
hard cut-off on the two copies of the uniform label space. -/
def StaticEstimate (K : Field) (X : Sheet) (T : ℝ) : Prop :=
  ∃ δ A L₀ : ℝ, 0 < δ ∧ 0 < A ∧
  ∀ μ : Measure Trajectory, IsProbabilityMeasure μ → μ.map label = dq →
  ∀ a t, 0 ≤ a → a ≤ t → t ≤ T → t-a ≤ δ →
  ∀ L : ℝ, L₀ ≤ L → ∀ σ ∈ Icc a t,
  ∀ r : Trajectory → ℝ, Measurable r → (∀ γ, exp (-12*L) ≤ r γ) →
  ∀ u : Trajectory → E, Measurable u → MemLp u 2 μ →
    eLpNorm' (frozenPeak K X μ T a t r u σ) (1+1/log L) μ ≤
      ENNReal.ofReal A * ENNReal.ofReal (L*log L) * eLpNorm' u (1+1/log L) μ

def instant (X : Sheet) (a t σ : ℝ) (γ : Trajectory) :=
  gap X (max a (min σ t)) γ

variable {K : Field} {Γ : Potential} {X : Sheet} {T a t L s σ : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem instant_eq (X : Sheet) (hσ : σ ∈ Icc a t) : instant X a t σ = gap X σ := by
  funext γ
  rw [instant,min_eq_left hσ.2,max_eq_right hσ.1]

theorem instant_bound (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) (σ : ℝ) (γ : Trajectory) : ‖instant X a t σ γ‖ ≤ running X a t γ :=
  gap_le_running hr.2.2.2 ha ht ⟨le_max_left _ _,max_le hat (min_le_right _ _)⟩ γ

theorem measurable_instant (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) : Measurable (uncurry (instant X a t)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro γ
    exact (continuous_gap hr.2.2.2 γ).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      (fun _ => Icc_subset_Icc ha ht ⟨le_max_left _ _,max_le hat (min_le_right _ _)⟩)
  exact fun _ => measurable_gap hr.2.2.2
    (Icc_subset_Icc ha ht ⟨le_max_left _ _,max_le hat (min_le_right _ _)⟩)

theorem measurable_frozen {α : Type*} [MeasurableSpace α]
    (K : Field) (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (L : ℝ) {σ s : α → ℝ} {γ η : α → Trajectory}
    (hσ : Measurable σ) (hs : Measurable s) (hγ : Measurable γ) (hη : Measurable η) :
    Measurable (fun z => frozen K X T (radius X a t L) (instant X a t (σ z))
      (σ z) (s z) (γ z) (η z)) := by
  have hx := measurable_refPos (ha.trans (hat.trans ht)) hr
  have hw := measurable_radius hr.2.2.2 ha hat ht L
  have hu := measurable_instant hr ha hat ht
  have hz : Measurable (fun z => refPair X T (s z) (γ z) (η z)) :=
    (hx.comp (hs.prodMk hγ)).sub (hx.comp (hs.prodMk hη))
  exact Measurable.ite (measurableSet_le hσ hs)
    ((measurable_linear K hz (hu.comp (hσ.prodMk hγ)) (hw.comp hγ)).sub
      (measurable_linear K hz (hu.comp (hσ.prodMk hη)) (hw.comp hη))) measurable_const

theorem frozen_bound (hg : IsGreen Γ K) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ s γ η, ‖frozen K X T (radius X a t L)
      (instant X a t σ) σ s γ η‖ ≤ C*(running X a t γ + running X a t η) := by
  obtain ⟨B,hB,_,hD,_⟩ := green_bounds hg
  let κ := exp (-12*L)
  let C := B/κ^3
  have hκ : 0 < κ := exp_pos _
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro σ s γ η
  have h (z : E) (ξ : Trajectory) :
      ‖linear K z (radius X a t L ξ) (instant X a t σ ξ)‖ ≤ C*running X a t ξ := by
    have hu := instant_bound hr ha hat ht σ ξ
    unfold linear
    split
    next hh =>
      have hf : κ ≤ radius X a t L ξ := radius_floor _ _ _ _ _
      have hd : κ ≤ td z 0 := by linarith only [hf,hκ,hh]
      have h := (hD z (nonzero_of_td (hκ.trans_le hd))).trans
        (div_le_div_of_nonneg_left hB.le (pow_pos hκ _) (pow_le_pow_left₀ hκ.le hd 3))
      exact ((fderiv ℝ K z).le_opNorm _).trans (mul_le_mul h hu (norm_nonneg _) hC.le)
    next => rw [norm_zero]; exact mul_nonneg hC.le ENNReal.toReal_nonneg
  unfold frozen
  split
  · rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (h _ γ) (h _ η))
  · rw [norm_zero]
    exact mul_nonneg hC.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end ColdSheet.Three.Weak
