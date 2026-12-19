/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Relative

/-! # The logarithm-squared comparison, also at zero softening -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
variable {w : Window} {t D ε a b d C M : ℝ} {Y : Sheet} {p q : E}
  {K : Field} {Γ χ : Potential}

lemma soft_approach (hg : IsGreen Γ K) (hχ : Mollifier χ) (hD : 0 < D) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (w : Window) (t : ℝ) (Y : Sheet),
    Regularity Y (w.interval t) → BallCount Y (w.interval t) D →
    ∀ a b : ℝ, Icc a b ⊆ w.interval t → ∀ d ∈ Ioc (0:ℝ) 1, ∀ p q,
    (∀ s ∈ Icc a b, td (Y.x s p) (Y.x s q) ≤ M*d) →
    ∀ ε ∈ Ioc (0:ℝ) 1,
    ‖∫ z, relativeField (softened K χ ε) Y p q z ∂Sheet.windowMeasure (Icc a b)‖ ≤
      A * d * (1-Real.log d)^2 := by
  obtain ⟨C,hC,hK⟩ := kernel_diff hg.2.1 (softBounds hg hχ) hM
  obtain ⟨G,hG,hgrade⟩ := graded_radius_bound hD one_pos le_rfl
  have hcube : 0 ≤ cubeCost D := by unfold cubeCost; positivity
  refine ⟨C*(G+8*cubeCost D),by positivity,?_⟩
  intro w t Y hr hc a b hab d hd p q hclose ε he
  let μ := winMeasure w t
  let ν := Sheet.windowMeasure (Icc a b)
  have hm : ν ≤ μ := Measure.prod_mono (Measure.restrict_mono hab le_rfl) le_rfl
  let R := radii Y ε p q
  let F := fun z => graded 1 d (R z) + 8 * (1/(d+R z)^3)
  obtain ⟨ig,bg⟩ := hgrade w t Y hr hc ε he p q d hd
  obtain ⟨ic,bc⟩ := cube_radii hD hr hc he p q hd
  have hf : Integrable F μ := ig.add (ic.const_mul 8)
  have hnn (z) : 0 ≤ F z := by
    have hR : 0 < R z := he.1.trans_le (radius_bounds he _ _ _ _).1
    have h := hd.1
    exact add_nonneg (graded_nonneg 1 h hR) (by positivity)
  have hz : ∀ᵐ z ∂ν, z.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  refine (norm_integral_le_of_norm_le ((hf.mono_measure hm).const_mul (C*d)) ?_).trans ?_
  · filter_upwards [hz] with z hz'
    apply relative_point hC he hd.1 _ z (hclose _ hz')
    exact fun x r hr hx y hy he' => ((hK ε he x r hr hx).2.2 y d hd.1 hy he').1
  · rw [integral_const_mul]
    have h1 : 1 ≤ 1-Real.log d := le_sub_iff_add_le.mpr (add_le_of_nonpos_right (Real.log_nonpos hd.1.le hd.2))
    refine (mul_le_mul_of_nonneg_left (integral_mono_measure hm
      (Eventually.of_forall hnn) hf) (mul_nonneg hC.le hd.1.le)).trans ?_
    unfold F R
    rw [integral_add ig (ic.const_mul 8),integral_const_mul]
    have bg' := bg.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by decide : 2 ≠ 0)) hG.le)
    refine (mul_le_mul_of_nonneg_left (add_le_add bg'
      (mul_le_mul_of_nonneg_left bc (by norm_num : (0:ℝ) ≤ 8))) (mul_nonneg hC.le hd.1.le)).trans_eq ?_
    ring

lemma approach_limit (hg : IsGreen Γ K) (hχ : Mollifier χ) (hD : 0 < D)
    (hr : Regularity Y (w.interval t)) (hc : BallCount Y (w.interval t) D)
    (hab : Icc a b ⊆ w.interval t) (ht : w.start ≤ t) (p : E) :
    Tendsto (fun ε => ∫ z, softened K χ ε (Sheet.separation Y p z)
      ∂Sheet.windowMeasure (Icc a b)) (𝓝[>] 0)
      (𝓝 (∫ z, K (Sheet.separation Y p z) ∂Sheet.windowMeasure (Icc a b))) := by
  obtain ⟨C,hC,hbound⟩ := Sheet.softened_majorant hg hχ (softBounds hg hχ)
  have hi := Sheet.invSq_of_count ht hD.le hr hc p
  have hm : Sheet.windowMeasure (Icc a b) ≤ Sheet.windowMeasure (w.interval t) :=
    Measure.prod_mono (Measure.restrict_mono hab le_rfl) le_rfl
  apply tendsto_integral_filter_of_dominated_convergence (fun z => C*Sheet.invSq Y p z)
    _ _ ((hi.mono_measure hm).const_mul C)
  · exact Eventually.of_forall fun z => Sheet.softened_converges hg hχ _
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
    have hs := (softBounds hg hχ).1 ε he.1
    apply AEStronglyMeasurable.mono_measure _ hm
    rw [Sheet.window_restrict]
    exact (hs.continuous.comp_continuousOn (Sheet.continuous_separation hr p)).aestronglyMeasurable
      (measurableSet_Icc.prod isCompact_cube.measurableSet)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he using
      Eventually.of_forall fun z => hbound ε he _

end ColdSheet.Three.Geometry
