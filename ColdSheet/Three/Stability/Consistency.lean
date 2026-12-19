/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Cutoff
import ColdSheet.Three.Stability.Kernel

/-! # L¹ error of changing the smoothing length on a fixed sheet -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Stability
open ColdSheet.Three.Limit
variable {K : Field} {Γ χ : Potential} {T D ε e : ℝ}

private lemma split {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f g : α → E} {s : Set α} {L B : ℝ} (hm : MeasurableSet s)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (ha : (∫ x in s, ‖f x‖ ∂μ) ≤ L) (hb : (∫ x in s, ‖g x‖ ∂μ) ≤ L)
    (hB : 0 ≤ B) (h : ∀ x ∈ sᶜ, ‖f x - g x‖ ≤ B) :
    (∫ x, ‖f x - g x‖ ∂μ) ≤ 2*L + μ.real univ * B := by
  have hi : Integrable (fun x => ‖f x - g x‖) μ := (hf.sub hg).norm
  rw [← integral_add_compl hm hi, two_mul]
  apply add_le_add
  · refine (setIntegral_mono_on hi.integrableOn (hf.norm.add hg.norm).integrableOn hm
      (fun x _ => norm_sub_le _ _)).trans ?_
    change (∫ x in s, ‖f x‖ + ‖g x‖ ∂μ) ≤ _
    rw [integral_add hf.norm.restrict hg.norm.restrict]
    exact add_le_add ha hb
  · refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness))
      hm.compl h).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) hB

theorem consistency (hg : IsGreen Γ K) (hχ : Mollifier χ) (hT : 0 ≤ T) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ e ∈ Ioc (0:ℝ) ε,
      ∀ X, Regularity X (Icc 0 T) → BallCount X (Icc 0 T) D → ∀ q,
      (∫ z, ‖pairKernel (softened K χ ε) X q z - pairKernel (softened K χ e) X q z‖
        ∂labelsTime T) ≤ A * ε^(1/8:ℝ) := by
  have hs := softBounds hg hχ
  obtain ⟨C,hC,hb⟩ := hs.2 0
  obtain ⟨F,hF,hfar⟩ := far_regularisations hg hχ
  obtain ⟨A,hA,ha⟩ := cutoff D C ((labelsTime T).real univ * F)
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with ε hcut hε e he X hr hc q
  obtain ⟨j,hhalf,hfour,hj⟩ := hcut
  let f := fun u (z : ℝ × E) =>
    pairKernel (softened K χ u) X q (clampTime T z.1,z.2)
  let d := separation X T q
  let S := region d j
  have hd := (separation_continuous hT hr q).measurable
  have hnear (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      Integrable (f u) (labelsTime T) ∧ (∫ z in S, ‖f u z‖ ∂labelsTime T) ≤ tailCost D C j := by
    have hm : Measurable (f u) := by
      have hx := continuous_on_clamp hT (regularity_continuousOn_x hr)
      exact ((hs.1 _ hu.1).continuous.comp
        ((hx.comp (continuous_fst.prodMk continuous_const)).sub hx)).measurable
    have hbound (z) : ‖f u z‖ ≤ C / (u + d z)^2 := by
      simpa only [f,d,pairKernel,separation,norm_iteratedFDeriv_zero,td_sub,Nat.add_zero] using
        hb _ hu (X.x (clampTime T z.1) q - X.x (clampTime T z.1) z.2)
    have hi : Integrable (f u) (labelsTime T) :=
      Integrable.of_bound hm.aestronglyMeasurable (C / u^2) (Eventually.of_forall fun z =>
        (hbound z).trans (div_le_div_of_nonneg_left hC.le (pow_pos hu.1 _)
          (pow_le_pow_left₀ hu.1.le (le_add_of_nonneg_right (td_nonneg _ _)) _)))
    exact ⟨hi,square_tail hd (fun _ => td_nonneg _ _) hD hC.le hu.1 hi.norm
      hbound (separation_count hc q) j⟩
  have hn := hnear ε hε
  have hn' := hnear e ⟨he.1,he.2.trans hε.2⟩
  have hgap (z) (hz : z ∈ Sᶜ) : ‖f ε z - f e z‖ ≤ F * scale j := by
    apply hfar ε e _ he.1 he.2 (scale_pos j) hhalf hfour
    rw [td_sub]
    exact (not_le.mp (show ¬d z ≤ scale j from hz)).le
  have htotal := split (region_meas hd j) hn.1 hn'.1 hn.2 hn'.2
    (mul_nonneg hF.le (scale_pos j).le) hgap
  rw [mul_assoc (labelsTime T |>.real univ)] at hj
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (htotal.trans hj)
  have ht : ∀ᵐ z ∂labelsTime T, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  simp only [f,clamp_eq hz]

end ColdSheet.Three.Stability
