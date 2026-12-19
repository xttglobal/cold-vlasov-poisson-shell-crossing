/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.ContrastGrowth
import ColdSheet.Three.Base

/-! # Selecting one growing coordinate before choosing the amplitude

In Section 11.1, P is the squared norm of the inverse-transformed
wave vector and Q is the pulled-back density divided by P. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Density

theorem dominant_direction {P Q b μ : Fin 3 → E → ℝ → ℝ} {T : ℝ}
    (hc : ∀ i q, ContinuousOn (P i q) (Ico 0 T) ∧ ContinuousOn (b i q) (Ico 0 T) ∧
      ContinuousOn (μ i q) (Ico 0 T))
    (h₀ : ∀ i q, b i q 0 = 0 ∧ μ i q 0 = 1)
    (hd : ∀ i q, ∀ t ∈ Ioo 0 T, 0 ≤ P i q t ∧ 0 ≤ Q i q t ∧
      HasDerivAt (b i q) (μ i q t * P i q t) t ∧ HasDerivAt (μ i q) (b i q t * Q i q t) t)
    (hu : ∀ M : ℝ, ∃ q, ∃ t ∈ Ico (0:ℝ) T, M < ∫ s in Ico 0 t, ∑ i, P i q s) :
    ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → ∃ q, ∃ t ∈ Ico (0:ℝ) T, 1 ≤ δ * b i q t := by
  by_contra! h
  choose δ hp hδ using h
  obtain ⟨q,t,ht,hbig⟩ := hu (∑ i, 1 / δ i)
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hi (i) : IntegrableOn (P i q) (Ico 0 t) :=
    ((hc i q).1.mono hsub).integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [integral_finsetSum _ (fun i _ => hi i)] at hbig
  apply hbig.not_ge
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := contrast_gain ht.1 ((hc i q).2.1.mono hsub) ((hc i q).2.2.mono hsub)
    (h₀ i q).1 (h₀ i q).2 ((hc i q).1.mono hsub)
    (fun s hs => (hd i q s (hsub' hs)).1)
    (fun s hs => (hd i q s (hsub' hs)).2.1)
    (fun s hs => (hd i q s (hsub' hs)).2.2.1)
    (fun s hs => (hd i q s (hsub' hs)).2.2.2)
  exact hh.trans ((lt_div_iff₀ (hp i)).mpr (by rw [mul_comm]; exact hδ i q t ht)).le

end ColdSheet.Three.Density
