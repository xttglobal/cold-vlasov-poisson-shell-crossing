/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Coords
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Comparing chart integrals

Each integrand is pushed to the image and extended by zero. The common
image gives one paired difference. The two complements give separate
one-sided errors. No regularity of either inverse is required. -/
noncomputable section
open Set MeasureTheory Function
namespace ColdSheet.Three.Geometry.Paired

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {D D' : Set Z} {F F' : Z → Z} {J J' : Z → EndZ} {A B : Z → E} {C C' : Z → ℝ}

def transfer (D : Set Z) (F : Z → Z) (J : Z → EndZ) (g : Z → G) : Z → G :=
  (F '' D).indicator fun y => let z := invFunOn F D y
    (det (J z))⁻¹ • g z

lemma transfer_eq (hi : InjOn F D) (J : Z → EndZ) (g : Z → G) {z} (hz : z ∈ D) :
    transfer D F J g (F z) = (det (J z))⁻¹ • g z := by
  rw [transfer,indicator_of_mem (mem_image_of_mem F hz)]
  simp only [hi.leftInvOn_invFunOn hz]

lemma transfer_off (J : Z → EndZ) (g : Z → G) {y} (hy : y ∉ F '' D) :
    transfer D F J g y = 0 :=
  indicator_of_notMem hy _

lemma transfer_integral [CompleteSpace G] (hm : MeasurableSet D)
    (hd : ∀ z ∈ D, HasFDerivWithinAt F (J z) D z) (hi : InjOn F D)
    (hp : ∀ z ∈ D, 0 < det (J z)) {g : Z → G} (hg : IntegrableOn g D) :
    Integrable (transfer D F J g) ∧ (∫ y, transfer D F J g y) = ∫ z in D, g z := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Z) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure E))
    infer_instance
  let T := fun y => let z := invFunOn F D y
    (det (J z))⁻¹ • g z
  have hs : MeasurableSet (F '' D) := measurable_image_of_fderivWithin hm hd hi
  have he : EqOn (fun z => |(J z).toLinearMap.det| • T (F z)) g D := by
    intro z hz
    change det (J z) • ((det (J (invFunOn F D (F z))))⁻¹ • g (invFunOn F D (F z))) = _
    rw [hi.leftInvOn_invFunOn hz,smul_inv_smul₀ (hp z hz).ne']
  change Integrable ((F '' D).indicator T) ∧ _
  constructor
  · rw [integrable_indicator_iff hs,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hm hd hi]
    exact hg.congr_fun he.symm hm
  · rw [transfer,integral_indicator hs,integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hi]
    exact setIntegral_congr_fun hm he

theorem transport
    (hm : MeasurableSet D) (hm' : MeasurableSet D')
    (hd : ∀ z ∈ D, HasFDerivWithinAt F (J z) D z)
    (hd' : ∀ z ∈ D', HasFDerivWithinAt F' (J' z) D' z)
    (hi : InjOn F D) (hi' : InjOn F' D')
    (hp : ∀ z ∈ D, 0 < det (J z)) (hp' : ∀ z ∈ D', 0 < det (J' z))
    (ha : IntegrableOn A D) (hb : IntegrableOn B D')
    (hc : IntegrableOn C D) (hc' : IntegrableOn C' D')
    (hc₀ : ∀ z ∈ D', 0 ≤ C' z)
    (hleft : ∀ z ∈ D, F z ∉ F' '' D' → ‖A z‖ ≤ C z)
    (hright : ∀ z ∈ D', F' z ∉ F '' D → ‖B z‖ ≤ C' z)
    (hpair : ∀ z ∈ D, ∀ z' ∈ D', F z = F' z' →
      ‖A z - (det (J z) / det (J' z')) • B z'‖ ≤ C z) :
    ‖(∫ z in D, A z) - ∫ z in D', B z‖ ≤ (∫ z in D, C z) + ∫ z in D', C' z := by
  obtain ⟨hA,hA'⟩ := transfer_integral hm hd hi hp ha
  obtain ⟨hB,hB'⟩ := transfer_integral hm' hd' hi' hp' hb
  obtain ⟨hC,hC'⟩ := transfer_integral hm hd hi hp hc
  obtain ⟨hD,hD'⟩ := transfer_integral hm' hd' hi' hp' hc'
  rw [← hA',← hB',← hC',← hD',← integral_sub hA hB,← integral_add hC hD]
  apply norm_integral_le_of_norm_le (hC.add hD)
  apply Filter.Eventually.of_forall
  intro y
  rw [Pi.add_apply]
  by_cases h : y ∈ F '' D
  · obtain ⟨z,hz,rfl⟩ := h
    rw [transfer_eq hi J A hz,transfer_eq hi J C hz]
    have hj := hp z hz
    by_cases h' : F z ∈ F' '' D'
    · obtain ⟨z',hz',he⟩ := h'
      rw [← he,transfer_eq hi' J' B hz',transfer_eq hi' J' C' hz']
      have hj' := hp' z' hz'
      have hv : (det (J z))⁻¹ • A z - (det (J' z'))⁻¹ • B z' =
          (det (J z))⁻¹ • (A z - (det (J z) / det (J' z')) • B z') := by
        rw [smul_sub,div_eq_mul_inv,mul_smul,inv_smul_smul₀ hj.ne']
      rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj),smul_eq_mul,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hpair z hz z' hz' he.symm) (inv_pos.mpr hj).le).trans
        (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hj').le (hc₀ _ hz')))
    rw [transfer_off J' B h',transfer_off J' C' h',sub_zero,add_zero,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hleft _ hz h') (inv_pos.mpr hj).le
  rw [transfer_off J A h,transfer_off J C h,zero_sub,norm_neg,zero_add]
  by_cases h' : y ∈ F' '' D'
  · obtain ⟨z,hz,rfl⟩ := h'
    have hj := hp' z hz
    rw [transfer_eq hi' J' B hz,transfer_eq hi' J' C' hz,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hright _ hz h) (inv_pos.mpr hj).le
  rw [transfer_off J' B h',transfer_off J' C' h',norm_zero]

end ColdSheet.Three.Geometry.Paired
