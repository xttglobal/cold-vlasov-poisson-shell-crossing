/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Budget

/-! # A quadratic estimate without a logarithmic partition

Square first. Of the two source labels, keep the one with larger radius.
For the other source the original fixed-radius row estimate now applies.
Symmetry puts the last row integral at its own radius as well. -/
noncomputable section
open MeasureTheory Filter Set Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem ordered_square {ι : Type*} [LinearOrder ι] [MeasurableSpace ι] [TopologicalSpace ι]
    [BorelSpace ι] [OrderClosedTopology ι] [SecondCountableTopology ι]
    {f : α → ℝ≥0∞} {r : α → ι} (hf : Measurable f) (hr : Measurable r)
    (g : α → ℝ≥0∞)
    (hb : ∀ y, (∫⁻ z, if r z ≤ r y then f z else 0 ∂μ) ≤ g y) :
    (∫⁻ y, f y ∂μ)^2 ≤ 2 * ∫⁻ y, f y * g y ∂μ := by
  let H := fun y z => f y * if r z ≤ r y then f z else 0
  have hm : Measurable (uncurry H) :=
    (hf.comp measurable_fst).mul (Measurable.ite
      (measurableSet_le (hr.comp measurable_snd) (hr.comp measurable_fst))
      (hf.comp measurable_snd) measurable_const)
  have h (y z) : f y * f z ≤ H y z + H z y := by
    rcases le_total (r y) (r z) with he|he
    · exact le_add_left (show f y * f z ≤ H z y by unfold H; rw [if_pos he,mul_comm])
    · exact le_add_right (show f y * f z ≤ H y z by unfold H; rw [if_pos he])
  have hi (y) : f y * (∫⁻ z, f z ∂μ) ≤ (∫⁻ z, H y z ∂μ) + ∫⁻ z, H z y ∂μ := by
    rw [← lintegral_const_mul _ hf,← lintegral_add_left (hm.of_uncurry_left (x := y))]
    exact lintegral_mono (h y)
  rw [sq,← lintegral_mul_const _ hf]
  refine (lintegral_mono hi).trans ?_
  have hI : Measurable (fun y => ∫⁻ z, H y z ∂μ) := hm.lintegral_prod_right'
  rw [lintegral_add_left hI, ← lintegral_lintegral_swap (f := H) hm.aemeasurable,
    ← two_mul]
  apply mul_le_mul_right
  refine lintegral_mono fun y => ?_
  unfold H
  rw [lintegral_const_mul _ (Measurable.ite (measurableSet_le hr measurable_const) hf measurable_const)]
  exact mul_le_mul_right (hb y) _

theorem ordered_pairs {P : α → α → ℝ → ℝ≥0∞} {r : α → ℝ} {A : ℝ≥0∞}
    (hr : Measurable r) (hs : ∀ x y l, P x y l = P y x l)
    (hp : ∀ x y l s, r x ≤ l → l ≤ s → P x y l ≤ P x y s)
    (hj : Measurable (uncurry fun x y => P x y (r x)))
    (hm : ∀ x, Measurable (fun y => P x y (max (r x) (r y))))
    (h : ∀ᵐ x ∂μ, ∀ l, r x ≤ l → (∫⁻ y, P x y l ∂μ) ≤ A * ENNReal.ofReal l) :
    eLpNorm' (pairTotal μ P r) 2 μ ≤ 2 * A * eLpNorm' r 2 μ := by
  let U := fun x y => P x y (r x) * ENNReal.ofReal (r x)
  have hu : Measurable (uncurry U) := hj.mul ((hr.comp measurable_fst).ennreal_ofReal)
  have hu' : Measurable (fun x => ∫⁻ y, U x y ∂μ) := hu.lintegral_prod_right'
  have hi : (∫⁻ x, ∫⁻ y, U x y ∂μ ∂μ) ≤ A * ∫⁻ x, ‖r x‖ₑ^2 ∂μ := by
    rw [← lintegral_const_mul _ (hr.enorm.pow_const (2:ℕ))]
    apply lintegral_mono_ae
    filter_upwards [h] with x hx
    unfold U
    rw [lintegral_mul_const _ (hj.of_uncurry_left (x := x)),sq, ← mul_assoc]
    have he : ENNReal.ofReal (r x) ≤ ‖r x‖ₑ := by
      rw [← ofReal_norm,Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact mul_le_mul' ((hx _ le_rfl).trans (mul_le_mul_right he _)) he
  have hrow : ∀ᵐ x ∂μ, (pairTotal μ P r x)^2 ≤
      2 * (A * ((∫⁻ y, U x y ∂μ) + ∫⁻ y, U y x ∂μ)) := by
    filter_upwards [h] with x hx
    let R := fun y => max (r x) (r y)
    have hh (y) : (∫⁻ z, if R z ≤ R y then P x z (R z) else 0 ∂μ) ≤
        A * ENNReal.ofReal (R y) := by
      refine le_trans (lintegral_mono fun z => ?_) (hx (R y) (le_max_left _ _))
      split
      next he => exact hp _ _ _ _ (le_max_left _ _) he
      next => exact zero_le
    refine (ordered_square (hm x) (measurable_const.max hr) _ hh).trans ?_
    apply mul_le_mul_right
    rw [← lintegral_add_left (hu.of_uncurry_left (x := x)),
      ← lintegral_const_mul (f := fun y => U x y + U y x) _ ((hu.of_uncurry_left (x := x)).add (hu.of_uncurry_right (y := x)))]
    apply lintegral_mono
    intro y
    change P x y (R y) * (A * ENNReal.ofReal (R y)) ≤ _
    rw [mul_left_comm]
    apply mul_le_mul_right
    rcases le_total (r x) (r y) with h'|h'
    · rw [show R y = r y from max_eq_right h',hs]
      exact le_add_left le_rfl
    · rw [show R y = r x from max_eq_left h']
      exact le_add_right le_rfl
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0:ℝ) < 2),
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0:ℝ) < 2)]
  simp only [enorm_eq_self, ENNReal.rpow_two]
  refine (lintegral_mono_ae hrow).trans ?_
  have h' : Measurable (fun x => ∫⁻ y, U y x ∂μ) := hu.lintegral_prod_left'
  have haux : Measurable (fun x => (∫⁻ y, U x y ∂μ) + ∫⁻ y, U y x ∂μ) := hu'.add h'
  rw [lintegral_const_mul _ (haux.const_mul A), lintegral_const_mul _ haux,
    lintegral_add_left hu',← lintegral_lintegral_swap (f := U) hu.aemeasurable,← two_mul]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hi _) _) _).trans_eq ?_
  rw [sq]; ac_rfl

end ColdSheet.Three.Weak
