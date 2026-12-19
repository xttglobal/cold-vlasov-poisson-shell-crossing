/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Rank2.Scalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Scalar amplification in the short-wave system

The derivative of bμ is a sum of squares. Its sign controls the
derivative of μ². Continuity fixes the positive branch of μ. -/
noncomputable section
open Set MeasureTheory Real ColdSheet.Rank2
namespace ColdSheet.Three.Density
variable {b μ P Q : ℝ → ℝ} {t : ℝ}

private lemma increases {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Ioo 0 t, 0 ≤ g s) (s) (hs : s ∈ Icc 0 t) :
    f 0 ≤ f s := by
  have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2
  exact neg_le_neg_iff.mp (le_of_deriv_nonpos (f := fun u => -f u)
    (f' := fun u => -g u) hs.1 (hc.neg.mono (Icc_subset_Icc_right hs.2))
    (fun u hu => (hd u (hsub hu)).neg) (fun u hu => neg_nonpos.mpr (hg u (hsub hu))))

lemma gain_nonnegative (hb : ContinuousOn b (Icc 0 t))
    (hm : ContinuousOn μ (Icc 0 t)) (hb₀ : b 0 = 0) (hm₀ : μ 0 = 1)
    (hP : ∀ s ∈ Ioo 0 t, 0 ≤ P s) (hQ : ∀ s ∈ Ioo 0 t, 0 ≤ Q s)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt b (μ s * P s) s)
    (hd' : ∀ s ∈ Ioo 0 t, HasDerivAt μ (b s * Q s) s) :
    ∀ s ∈ Icc 0 t, 1 ≤ μ s := by
  have hprod (s) (hs : s ∈ Icc 0 t) : 0 ≤ b s * μ s := by
    have h := increases (hb.mul hm)
      (g := fun u => μ u * P u * μ u + b u * (b u * Q u))
      (fun u hu => (hd u hu).mul (hd' u hu)) (fun u hu => by
        have h₁ := mul_nonneg (sq_nonneg (μ u)) (hP u hu)
        have h₂ := mul_nonneg (sq_nonneg (b u)) (hQ u hu)
        linarith only [h₁,h₂]) s hs
    simpa only [Pi.mul_apply,hb₀,zero_mul] using h
  have hsquare (s) (hs : s ∈ Icc 0 t) : 1 ≤ μ s * μ s := by
    have h := increases (hm.mul hm)
      (g := fun u => b u * Q u * μ u + μ u * (b u * Q u))
      (fun u hu => (hd' u hu).mul (hd' u hu)) (fun u hu => by
        have h₁ := mul_nonneg (hprod u (Ioo_subset_Icc_self hu)) (hQ u hu)
        linarith only [h₁]) s hs
    simpa only [Pi.mul_apply,hm₀,one_mul] using h
  intro s hs
  have hmu : 0 < μ s := by
    by_contra! hn
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc' hs.1 (hm.mono (Icc_subset_Icc_right hs.2))
      (show (0:ℝ) ∈ Icc (μ s) (μ 0) from ⟨hn,by rw [hm₀]; exact zero_le_one⟩)
    have h := hsquare r ⟨hr.1,hr.2.trans hs.2⟩
    rw [he,mul_zero] at h
    exact zero_lt_one.not_ge h
  by_contra! hlt
  exact (hsquare s hs).not_gt ((mul_lt_of_lt_one_right hmu hlt).trans hlt)

theorem contrast_gain (ht : 0 ≤ t) (hb : ContinuousOn b (Icc 0 t))
    (hm : ContinuousOn μ (Icc 0 t)) (hb₀ : b 0 = 0) (hm₀ : μ 0 = 1)
    (hc : ContinuousOn P (Icc 0 t)) (hP : ∀ s ∈ Ioo 0 t, 0 ≤ P s)
    (hQ : ∀ s ∈ Ioo 0 t, 0 ≤ Q s)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt b (μ s * P s) s)
    (hd' : ∀ s ∈ Ioo 0 t, HasDerivAt μ (b s * Q s) s) :
    (∫ s in Ico 0 t, P s) ≤ b t := by
  have hu := gain_nonnegative hb hm hb₀ hm₀ hP hQ hd hd'
  have hi : IntegrableOn (fun s => μ s * P s) (Icc 0 t) := (hm.mul hc).integrableOn_Icc
  have he : (∫ s in Ico 0 t, μ s * P s) = b t := by
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hb hd
      ((hm.mul hc).intervalIntegrable_of_Icc ht)
    simpa only [hb₀,sub_zero] using h
  refine le_trans ?_ he.le
  rw [integral_Ico_eq_integral_Ioo,integral_Ico_eq_integral_Ioo]
  exact setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hi.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun s hs =>
      le_mul_of_one_le_left (hP s hs) (hu s (Ioo_subset_Icc_self hs))

end ColdSheet.Three.Density
