/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! # Compare a velocity with the integral of a continuous scalar majorant -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Sheet

theorem norm_le_integral_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v v' : ℝ → H} {g : ℝ → ℝ} {t T a D : ℝ} (ht : t ∈ Icc 0 T)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt v (v' s) (Icc 0 T) s)
    (hi : ‖v 0‖ ≤ a) (hg : ContinuousOn g (Icc 0 T)) (hp : ∀ s, 0 ≤ g s) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 t, ‖v' s‖ ≤ D * g s) :
    ‖v t‖ ≤ a + D * ∫ s in Icc 0 T, g s := by
  have hT := ht.1.trans ht.2
  let f := IccExtend hT ((Icc 0 T).restrict g)
  have hf : Continuous f := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hg)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : f s = g s := IccExtend_of_mem hT _ hs
  let G := fun z => a + D * ∫ s in (0:ℝ)..z, f s
  have hG (z : ℝ) : HasDerivAt G (D * f z) z := by
    have hh := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 z)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    exact (hh.const_mul D).const_add a
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h : ‖v t‖ ≤ G t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := v')
      (fun s hs => ((hd s (hsub hs)).continuousWithinAt.mono hsub)) ?_
      (by simpa [G] using hi) hG ?_ (right_mem_Icc.mpr ht.1)
    · intro s hs
      exact ((hd s (hsub (Ico_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)
    · intro s hs
      have hs' := Ico_subset_Icc_self hs
      rw [he s (hsub hs')]
      exact hb s hs'
  apply h.trans
  unfold G
  rw [intervalIntegral.integral_of_le ht.1,restrict_Ioc_eq_restrict_Icc]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hD
  apply le_trans (b := ∫ s in Icc 0 t, g s)
  · exact le_of_eq (setIntegral_congr_fun measurableSet_Icc fun s hs => he s (hsub hs))
  · exact setIntegral_mono_set hg.integrableOn_Icc (Eventually.of_forall hp) (Eventually.of_forall hsub)

end ColdSheet.Three.Sheet
