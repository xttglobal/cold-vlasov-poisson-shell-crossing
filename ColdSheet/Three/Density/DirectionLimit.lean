/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Direction

/-! # A square-root collapse suffices to amplify one coordinate

If the squared norm of a unit vector's image is bounded by C(T-t),
the sum of squared inverse stretches dominates a multiple of 1/(T-t).
The logarithmic divergence already contradicts bounded contrast. -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.Density

theorem inverse_stretch_diverges {P : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hp : ContinuousOn P (Ico 0 T))
    (hl : ∀ s ∈ Ico 0 T, c ≤ P s * (T-s))
    (M : ℝ) : ∃ t ∈ Ico (0:ℝ) T, M < ∫ s in Ico 0 t, P s := by
  let L := (|M|+1)/c
  have hL : 0 < L := by unfold L; positivity
  let t := T - T * exp (-L)
  have he : T-t = T * exp (-L) := sub_sub_cancel _ _
  have ht : t ∈ Ico 0 T := by
    refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right hT.le (exp_le_one_iff.mpr (by linarith))),
      sub_lt_self _ (by positivity)⟩
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hpos (s) (hs : s ∈ Icc 0 t) : 0 < T-s := sub_pos.mpr (hsub hs).2
  have hi : ContinuousOn (fun s => c / (T-s)) (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (hpos s hs).ne')
  have hd (s) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun u => -(c * log (T-u))) (c/(T-s)) s := by
    have hg := ((((hasDerivAt_id' s).const_sub T).log (hpos s (Ioo_subset_Icc_self hs)).ne').const_mul c).neg
    simp only [neg_div, mul_neg, neg_neg, ← mul_div_assoc, mul_one] at hg
    exact hg
  have hf : ContinuousOn (fun u => -(c * log (T-u))) (Icc 0 t) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).log
      (fun s hs => (hpos s hs).ne'))).neg
  refine ⟨t,ht, lt_of_lt_of_le (b := ∫ s in Ico 0 t, c/(T-s)) ?_ ?_⟩
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hf hd
        (hi.intervalIntegrable_of_Icc ht.1), he,log_mul hT.ne' (exp_pos _).ne', log_exp,sub_zero]
    have hL' : L*c = |M|+1 := div_mul_cancel₀ _ hc.ne'
    linarith only [hL',le_abs_self M]
  · exact setIntegral_mono_on (hi.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      ((hp.mono hsub).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      measurableSet_Ico fun s hs => (div_le_iff₀ (hpos s (Ico_subset_Icc_self hs))).mpr
        (hl s (hsub (Ico_subset_Icc_self hs)))

open scoped RealInnerProductSpace

/-- Pairing a collapsing vector with the inverse-transformed coordinate waves. -/
lemma inverse_stretch_lower (v y : E) (m : Fin 3 → E) (hv : ‖v‖ = 1)
    (hm : ∀ i, ⟪y, m i⟫ = v i) : 1 ≤ ‖y‖^2 * (∑ i, ‖m i‖^2) := by
  have hv' : ∑ i, (v i)^2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
  rw [← hv', Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hm i, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem amplification_from_collapse {P Q b μ : Fin 3 → E → ℝ → ℝ} {T : ℝ}
    (hc : ∀ i q, ContinuousOn (P i q) (Ico 0 T) ∧ ContinuousOn (b i q) (Ico 0 T) ∧
      ContinuousOn (μ i q) (Ico 0 T))
    (h₀ : ∀ i q, b i q 0 = 0 ∧ μ i q 0 = 1)
    (hd : ∀ i q, ∀ t ∈ Ioo 0 T, 0 ≤ P i q t ∧ 0 ≤ Q i q t ∧
      HasDerivAt (b i q) (μ i q t * P i q t) t ∧ HasDerivAt (μ i q) (b i q t * Q i q t) t)
    (hT : 0 < T) (q : E) (C : ℝ) (hC : 0 < C) (y : ℝ → E)
    (hbound : ∀ s ∈ Ico 0 T, ‖y s‖^2 ≤ C*(T-s))
    (hinv : ∀ s ∈ Ico 0 T, 1 ≤ ‖y s‖^2 * (∑ i, P i q s)) :
    ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → ∃ q, ∃ t ∈ Ico (0:ℝ) T, 1 ≤ δ * b i q t := by
  apply dominant_direction hc h₀ hd
  intro M
  refine ⟨q, inverse_stretch_diverges hT (one_div_pos.mpr hC)
    (continuousOn_finsetSum _ (fun i _ => (hc i q).1)) ?_ M⟩
  intro s hs
  have hn : 0 ≤ ∑ i, P i q s := by
    by_contra! hneg
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖y s‖) hneg.le
    exact zero_lt_one.not_ge ((hinv s hs).trans h)
  exact (div_le_iff₀ hC).mpr ((hinv s hs).trans
    ((mul_le_mul_of_nonneg_right (hbound s hs) hn).trans_eq (by ring)))

end ColdSheet.Three.Density
