/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import ColdSheet.Three.Torus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Interpolation at the remaining time scale

For d ≤ T−t use the α estimate, and for d ≥ T−t use the uniform
estimate. This avoids a separate interpolation theorem. -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.BeforeTime

lemma time_power {T a : ℝ} (hT : 0 < T) (ha : -1 < a) :
    IntegrableOn (fun t => (T-t)^a) (Ico 0 T) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := T) (b := 0) ha).comp_sub_left T
  rw [sub_self,sub_zero] at h
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le hT.le).mp h

lemma interpolate {M : E → Mat} {α β C τ : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hab : β < α) (hC : 0 ≤ C)
    (hs : ∀ q, ‖M q‖ ≤ C * τ^(α-1))
    (hh : HolderBound M α (C/τ)) :
    HolderBound M β (2*C * τ^(α-β-1)) := by
  intro p q
  let d := td p q
  have hd := td_nonneg p q
  have ha : 0 < α-β := sub_pos.mpr hab
  have hnew := rpow_nonneg hτ.le (α-β-1)
  by_cases h : d ≤ τ
  · have hp : d^α ≤ τ^(α-β)*d^β := by
      have he : d^α = d^(α-β)*d^β := by
        rw [← Real.rpow_add_of_nonneg hd ha.le hβ.le,sub_add_cancel]
      rw [he]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hd h ha.le) (rpow_nonneg hd _)
    refine (hh p q).trans ((mul_le_mul_of_nonneg_left hp (div_nonneg hC hτ.le)).trans ?_)
    rw [rpow_sub_one hτ.ne',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith : C ≤ 2*C) (div_nonneg (rpow_nonneg hτ.le _) hτ.le))
      (rpow_nonneg hd _)
  · have hp := rpow_le_rpow hτ.le (le_of_not_ge h) hβ.le
    refine ((norm_sub_le _ _).trans (add_le_add (hs p) (hs q))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hnew))
    rw [mul_assoc,← rpow_add hτ,show α-β-1+β = α-1 by ring]
    ring_nf
    exact le_rfl

lemma integrable_holder {M : ℝ → E → Mat} {α β C T : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hab : β < α) (hC : 0 ≤ C)
    (hs : ∀ t ∈ Ico 0 T, ∀ q, ‖M t q‖ ≤ C * (T-t)^(α-1))
    (hh : ∀ t ∈ Ico 0 T, HolderBound (M t) α (C/(T-t))) :
    ∃ w : ℝ → ℝ, IntegrableOn w (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ q, ‖M t q‖ ≤ w t) ∧
      ∀ t ∈ Ico 0 T, HolderBound (M t) β (w t) := by
  refine ⟨fun t => C * (T-t)^(α-1) + 2*C * (T-t)^(α-β-1),?_,?_,?_⟩
  · exact ((time_power hT (a := α-1) (by linarith)).const_mul C).add
      ((time_power hT (a := α-β-1) (by linarith)).const_mul (2*C))
  · intro t ht q
    have ht' := sub_pos.mpr ht.2
    exact (hs t ht q).trans (le_add_of_nonneg_right (by positivity))
  · intro t ht p q
    have ht' := sub_pos.mpr ht.2
    exact (interpolate ht' hβ hab hC (hs t ht) (hh t ht) p q).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (rpow_nonneg (td_nonneg p q) _))

end ColdSheet.Three.BeforeTime
