/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Ordered
import ColdSheet.Three.Weak.PrimitiveNorm

/-! # Positive smoothing from one-sided row bounds

The first use has variable radii and amplitudes equal to those radii.
The second use has a common radius and arbitrary amplitudes. -/
noncomputable section
open MeasureTheory Filter Set Function
open scoped ENNReal
namespace ColdSheet.Three.Weak
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {h : α → β → ℝ≥0∞} {f : α → ℝ≥0∞} {A : ℝ≥0∞}

def spread (μ : Measure α) (h : α → β → ℝ≥0∞) (f : α → ℝ≥0∞) (z : β) :=
  ∫⁻ x, h x z * f x ∂μ

theorem measurable_spread (μ : Measure α) [SFinite μ]
    (hh : Measurable (uncurry h)) (hf : Measurable f) :
    Measurable (spread μ h f) :=
  (hh.mul (hf.comp measurable_fst)).lintegral_prod_left'

def OverlapBound (μ : Measure α) (ν : Measure β) (h : α → β → ℝ≥0∞)
    (r : α → ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ x, (∫⁻ y, if r y ≤ r x then ∫⁻ z, h x z * h y z ∂ν else 0 ∂μ) ≤ A

theorem spread_energy {r : α → ℝ} (hh : Measurable (uncurry h)) (hf : Measurable f)
    (hr : Measurable r) (ho : ∀ x y, f y ≤ f x → r y ≤ r x)
    (hb : OverlapBound μ ν h r A) :
    (∫⁻ z, (spread μ h f z)^2 ∂ν) ≤ 2 * A * ∫⁻ x, (f x)^2 ∂μ := by
  let H := fun x y z => if r y ≤ r x then h x z * h y z else 0
  have hm : Measurable (fun p : (β × α) × α => H p.1.2 p.2 p.1.1) :=
    Measurable.ite (measurableSet_le (hr.comp measurable_snd)
      (hr.comp (measurable_snd.comp measurable_fst)))
      ((hh.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_fst))).mul
      (hh.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))) measurable_const
  let V := fun z x => (f x)^2 * ∫⁻ y, H x y z ∂μ
  have hv : Measurable (uncurry V) :=
    ((hf.comp measurable_snd).pow_const (2:ℕ)).mul hm.lintegral_prod_right
  have hv' (x) : (∫⁻ z, V z x ∂ν) ≤ (f x)^2 * A := by
    have hm' : Measurable (uncurry fun z y => H x y z) := hm.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    unfold V
    rw [lintegral_const_mul (f := fun z => ∫⁻ y, H x y z ∂μ) _ hm'.lintegral_prod_right',
      lintegral_lintegral_swap (f := fun z y => H x y z) hm'.aemeasurable]
    apply mul_le_mul_right
    refine le_trans (lintegral_mono (fun y => ?_)) (hb x)
    by_cases h' : r y ≤ r x <;> simp [H,h']
  have hk (z) : (spread μ h f z)^2 ≤ 2 * ∫⁻ x, V z x ∂μ := by
    let u := fun x => h x z * f x
    let g := fun x => f x * ∫⁻ y, if r y ≤ r x then h y z else 0 ∂μ
    have hu := (hh.of_uncurry_right (y := z)).mul hf
    have hy (x) : Measurable (fun y => if r y ≤ r x then h y z else 0) :=
      Measurable.ite (measurableSet_le hr measurable_const)
        (hh.of_uncurry_right (y := z)) measurable_const
    have hu' (x) : (∫⁻ y, if f y ≤ f x then u y else 0 ∂μ) ≤ g x := by
      unfold g
      rw [← lintegral_const_mul _ (hy x)]
      apply lintegral_mono
      intro y
      dsimp only [u]
      split
      next hh' =>
        rw [if_pos (ho x y hh'),mul_comm]
        exact mul_le_mul_left hh' _
      next => exact zero_le
    refine (ordered_square hu hf g hu').trans ?_
    apply mul_le_mul_right
    apply lintegral_mono
    intro x
    have he : (∫⁻ y, H x y z ∂μ) = h x z * ∫⁻ y, if r y ≤ r x then h y z else 0 ∂μ := by
      rw [← lintegral_const_mul _ (hy x)]
      apply lintegral_congr
      intro y
      unfold H
      split <;> simp
    change u x * g x ≤ V z x
    unfold V u g
    rw [he,sq]
    exact le_of_eq (by ac_rfl)
  refine (lintegral_mono hk).trans ?_
  rw [lintegral_const_mul (f := fun z => ∫⁻ x, V z x ∂μ) _ hv.lintegral_prod_right',
    lintegral_lintegral_swap (f := V) hv.aemeasurable,
    mul_assoc, mul_comm A, ← lintegral_mul_const (f := fun x => f x ^ 2) _ (hf.pow_const (2:ℕ))]
  exact mul_le_mul_right (lintegral_mono hv') _

theorem norm_sq_integral {W : Type*} [ENorm W] (f : α → W) (μ : Measure α) :
    eLpNorm' f 2 μ ^ (2:ℕ) = ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  have he := lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := f) (μ := μ)
    (by norm_num : (0:ℝ) < 2)
  simp only [ENNReal.rpow_two] at he
  exact he.symm

lemma sqrt_energy {x y A : ℝ≥0∞} (h : x^2 ≤ A*y^2) : x ≤ A^(1/(2:ℝ)) * y := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤2), ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_two]
  exact h

def sampleMean (ν : Measure β) (h : α → β → ℝ≥0∞) (g : β → ℝ≥0∞) (x : α) :=
  ∫⁻ z, h x z * g z ∂ν

theorem measurable_sampleMean (ν : Measure β) [SFinite ν] {g : β → ℝ≥0∞}
    (hh : Measurable (uncurry h)) (hg : Measurable g) :
    Measurable (sampleMean ν h g) :=
  (hh.mul (hg.comp measurable_snd)).lintegral_prod_right'

theorem sample_norm {g : β → ℝ≥0∞} (hh : Measurable (uncurry h))
    (hg : Measurable g) {κ : ℝ} (hb : OverlapBound μ ν h (fun _ => κ) A)
    (hu : eLpNorm' (sampleMean ν h g) 2 μ ≠ ∞) :
    eLpNorm' (sampleMean ν h g) 2 μ ≤ (2*A)^(1/(2:ℝ)) * eLpNorm' g 2 ν := by
  let u := sampleMean ν h g
  have hm : Measurable u := measurable_sampleMean ν hh hg
  have hp : (2:ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₁ : eLpNorm' (spread μ h u) 2 ν ≤ (2*A)^(1/(2:ℝ)) * eLpNorm' u 2 μ := by
    apply sqrt_energy
    rw [norm_sq_integral,norm_sq_integral]
    exact spread_energy hh hm measurable_const (fun _ _ _ => le_rfl) hb
  have h₂ : (∫⁻ z, spread μ h u z * g z ∂ν) ≤ eLpNorm' (spread μ h u) 2 ν * eLpNorm' g 2 ν :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp (measurable_spread μ hh hm).aemeasurable hg.aemeasurable
  have he : (∫⁻ x, (u x)^2 ∂μ) = ∫⁻ z, spread μ h u z * g z ∂ν := by
    let U := fun x z => (h x z * u x) * g z
    have hU : Measurable (uncurry U) := (hh.mul (hm.comp measurable_fst)).mul (hg.comp measurable_snd)
    have hx (x) : (u x)^2 = ∫⁻ z, U x z ∂ν := by
      rw [sq]
      conv_lhs => lhs; unfold u sampleMean
      rw [← lintegral_mul_const (f := fun z => h x z * g z) _ ((hh.of_uncurry_left (x := x)).mul hg)]
      exact lintegral_congr (fun z => mul_right_comm _ _ _)
    simp_rw [hx]
    rw [lintegral_lintegral_swap (f := U) hU.aemeasurable]
    apply lintegral_congr
    intro z
    exact lintegral_mul_const _ ((hh.of_uncurry_right (y := z)).mul hm)
  by_cases h0 : eLpNorm' u 2 μ = 0
  · exact h0.le.trans zero_le
  apply (ENNReal.mul_le_mul_iff_left h0 hu).mp
  change eLpNorm' u 2 μ * eLpNorm' u 2 μ ≤ _
  rw [← sq,norm_sq_integral]
  simp only [enorm_eq_self,he]
  refine h₂.trans ((mul_le_mul_left h₁ _).trans_eq ?_)
  ac_rfl

end ColdSheet.Three.Weak
