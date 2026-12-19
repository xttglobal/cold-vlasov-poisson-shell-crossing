/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Deformation
import ColdSheet.Three.Before.Endpoint
import ColdSheet.Three.Before.Interpolate
import ColdSheet.Three.Density.Reference

/-! # From single-time field estimates to the complete crossing input -/
noncomputable section
open Set MeasureTheory Real
open scoped ContDiff
namespace ColdSheet.Three
open BeforeTime
variable {Γ φ : Potential} {K : Field} {X : Sheet} {T c M m : ℝ}

lemma all_rank_margin (hφ : InG K φ) (h : Classical K φ X (Ico 0 T))
    (hm : ∀ t ∈ Ico 0 T, ∀ q, ‖A X t q‖ ≤ M) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Ico 0 T, ∀ q, m ≤ σ₂ (A X t q) := by
  obtain ⟨a,ε,ha,hε,hr⟩ := hφ.2
  obtain ⟨b,hb,hb'⟩ := Density.rank_compact M hε
  refine ⟨min a b,lt_min ha hb,fun t ht q => ?_⟩
  rcases le_total (J X t q) ε with hj | hj
  · exact (min_le_left _ _).trans (hr _ _ h t ht q hj)
  · exact (min_le_right _ _).trans (hb' _ (hm t ht q) hj)

lemma one_exponent (h : Classical K φ X (Ico 0 T)) (hT : 0 < T) (hc : 0 < c)
    (hj : ∀ t ∈ Ico 0 T, ∀ q, c*(T-t) ≤ J X t q)
    (ha : ∀ t ∈ Ico 0 T, ∀ q, ‖A X t q‖ ≤ M)
    (hr : ∀ t ∈ Ico 0 T, ∀ q, m ≤ σ₂ (A X t q))
    {α : ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    {C : ℝ} (hC : 0 < C)
    (hhold : ∀ (H l : ℝ), exp 1 ≤ H → 0 < l → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
      (∀ q, ‖fderiv ℝ Y q‖ ≤ M ∧ m ≤ σ₂ (fderiv ℝ Y q) ∧ l ≤ jac Y q) →
      HolderBound (fderiv ℝ Y) α H → HolderBound (fderiv ℝ (F K Y)) α (C * H * log H / l))
    (hsup : ∀ H : ℝ, exp 1 ≤ H → ∃ D : ℝ, 0 < D ∧
      ∀ l : ℝ, 0 < l → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
        (∀ q, ‖fderiv ℝ Y q‖ ≤ M ∧ m ≤ σ₂ (fderiv ℝ Y q) ∧ l ≤ jac Y q) →
        HolderBound (fderiv ℝ Y) α H → ∀ q, ‖fderiv ℝ (F K Y) q‖ ≤ D*l^(α-1)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t ∈ Ico 0 T, ∀ q, ‖accelDeriv K X t q‖ ≤ B*(T-t)^(α-1)) ∧
      ∀ t ∈ Ico 0 T, HolderBound (accelDeriv K X t) α (B/(T-t)) := by
  have hbound (s) (hs : s ∈ Ico 0 T) (H) (hH : exp 1 ≤ H) (hA : HolderBound (A X s) α H) :
      HolderBound (accelDeriv K X s) α (C/c * H * log H / (T-s)) := by
    rw [show C/c * H * log H / (T-s) = C * H * log H / (c*(T-s)) by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]; ring]
    exact hhold H _ hH (mul_pos hc (sub_pos.mpr hs.2)) _
      (h.1.2.1 s hs).1 (slice_smooth h.1.2.2.1 hs) (fun q =>
        ⟨ha s hs q,hr s hs q,hj s hs q⟩) hA
  obtain ⟨H,hH,hA⟩ := deformation_holder h.1 hT hα.2.le (div_pos hC hc).le hbound
  obtain ⟨D,hD,hD'⟩ := hsup H hH
  let B := max (D*c^(α-1)) (C/c * H * log H)
  refine ⟨B,le_trans (by positivity) (le_max_left _ _),?_,?_⟩
  · intro t ht q
    have hτ := sub_pos.mpr ht.2
    have he := hD' _ (mul_pos hc hτ) _ (h.1.2.1 t ht).1 (slice_smooth h.1.2.2.1 ht)
      (fun p => ⟨ha t ht p,hr t ht p,hj t ht p⟩) (hA t ht) q
    rw [mul_rpow hc.le hτ.le,← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hτ.le _))
  · intro t ht p q
    exact (hbound t ht H hH (hA t ht) p q).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr ht.2.le))
      (rpow_nonneg (td_nonneg _ _) _))

theorem inputs_from_layers (hg : IsGreen Γ K) (h : Classical K φ X (Ico 0 T))
    (hT : 0 < T) (hc : 0 < c) (hj : ∀ t ∈ Ico 0 T, ∀ q, c*(T-t) ≤ J X t q)
    (ha : ∀ t ∈ Ico 0 T, ∀ q, ‖A X t q‖ ≤ M)
    (hr : ∀ t ∈ Ico 0 T, ∀ q, m ≤ σ₂ (A X t q))
    -- Hypothesis: Section 4.4, Hölder estimate for a fixed map by layer counting.
    (hhold : ∀ α ∈ Ioo (0:ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ (H l : ℝ), exp 1 ≤ H → 0 < l → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
        (∀ q, ‖fderiv ℝ Y q‖ ≤ M ∧ m ≤ σ₂ (fderiv ℝ Y q) ∧ l ≤ jac Y q) →
        HolderBound (fderiv ℝ Y) α H → HolderBound (fderiv ℝ (F K Y)) α (C * H * log H / l))
    -- Hypothesis: Section 4.4, the improved sup bound using the second count.
    (hsup : ∀ α ∈ Ioo (0:ℝ) 1, ∀ H : ℝ, exp 1 ≤ H → ∃ D : ℝ, 0 < D ∧
      ∀ l : ℝ, 0 < l → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
        (∀ q, ‖fderiv ℝ Y q‖ ≤ M ∧ m ≤ σ₂ (fderiv ℝ Y q) ∧ l ≤ jac Y q) →
        HolderBound (fderiv ℝ Y) α H → ∀ q, ‖fderiv ℝ (F K Y) q‖ ≤ D*l^(α-1)) :
    Classical K φ (closeSheet K X) (Ico 0 T) ∧ Inputs (closeSheet K X) T := by
  refine close_inputs hg h hT ⟨c,hc,hj⟩ ?_
  intro β hβ
  obtain ⟨α,haβ,ha'⟩ := exists_between hβ.2
  have hα : α ∈ Ioo (0:ℝ) 1 := ⟨hβ.1.trans haβ,ha'⟩
  obtain ⟨C,hC,hC'⟩ := hhold α hα
  obtain ⟨B,hB,hB₁,hB₂⟩ := one_exponent h hT hc hj ha hr hα hC hC' (hsup α hα)
  exact integrable_holder hT hβ.1 haβ hB hB₁ hB₂

end ColdSheet.Three
