/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.PrimitiveHolder
import ColdSheet.Three.Before.Anchor

/-! # The endpoint and its spatial derivative in one integration step -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three.BeforeTime
variable {u : Field} {f : ℝ → Field} {T β : ℝ} {w : ℝ → ℝ}

theorem step_regular (hT : 0 < T) (hβ : β ≤ 1)
    (hu : ContDiff ℝ ∞ u) (hup : Periodic3 (fderiv ℝ u))
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn w (Ico 0 T))
    (hb : ∀ s ∈ Ico 0 T, ∀ q, ‖f s q‖ ≤ w s ∧ ‖D f s q‖ ≤ w s)
    (hh : ∀ s ∈ Ico 0 T, HolderBound (D f s) β (w s)) :
    (∀ q, Tendsto (fun t => primitive u f t q) (𝓝[<] T) (𝓝 (primitive u f T q))) ∧
    Differentiable ℝ (primitive u f T) ∧ HolderLimit (D (primitive u f)) T β ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, HolderBound (D (primitive u f) t) β C := by
  have hd {t : ℝ} (ht : t ≤ T) := primitive_deriv (hu.differentiable (by simp)) hf hi hb ht
  have he {t : ℝ} (ht : t ≤ T) :
      D (primitive u f) t = primitive (fderiv ℝ u) (D f) t :=
    funext fun q => (hd ht q).fderiv
  have hc : ContinuousOn (Function.uncurry (D f)) (Ico 0 T ×ˢ univ) :=
    continuousOn_label_derivative hf
  have hD := fun s hs q => (hb s hs q).2
  refine ⟨fun q => primitive_tendsto hT q
    (idem_integrable hf.continuousOn hi (fun s hs p => (hb s hs p).1) q),
    fun q => (hd le_rfl q).differentiableAt,?_,?_⟩
  · intro δ hδ
    filter_upwards [self_mem_nhdsWithin,
      primitive_limit (u := fderiv ℝ u) hT hc hi hD hh δ hδ] with t ht h
    rw [he (le_of_lt ht),he le_rfl]
    exact h
  · obtain ⟨C,hC,hC'⟩ := smooth_holder hup (hu.fderiv_right (m := ∞) (by simp))
    let B := C + ∫ s in Ico 0 T, w s
    refine ⟨max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
    intro t ht p q
    rw [he ht.2]
    exact (primitive_holder (hC' β hβ) hc hi hD hh ht.2 p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (td_nonneg _ _) _))

theorem step_uniform (hT : 0 < T) (hβ : β ≤ 1)
    (hu : ContDiff ℝ ∞ u) (hup : Periodic3 u)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn w (Ico 0 T))
    (hb : ∀ s ∈ Ico 0 T, ∀ q, ‖f s q‖ ≤ w s ∧ ‖D f s q‖ ≤ w s)
    (hh : ∀ s ∈ Ico 0 T, HolderBound (D f s) β (w s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T,
      (∀ q, ‖primitive u f t q‖ ≤ C ∧ ‖D (primitive u f) t q‖ ≤ C) ∧
      HolderBound (D (primitive u f) t) β C := by
  obtain ⟨A,hA⟩ := hup.bounded hu.continuous
  obtain ⟨B,hB⟩ := hup.derivative.bounded (hu.continuous_fderiv (by simp))
  obtain ⟨C,hC,hC'⟩ := (step_regular hT hβ hu hup.derivative hf hi hb hh).2.2.2
  let I := ∫ s in Ico 0 T, w s
  let L := max C (max (A+I) (B+I))
  have hcl : C ≤ L := le_max_left _ _
  refine ⟨L,hC.trans_le hcl,fun t ht => ⟨?_,?_⟩⟩
  · intro q
    refine ⟨(primitive_bound hA hi (fun s hs p => (hb s hs p).1) ht.2 q).trans
      ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
    rw [D,(primitive_deriv (hu.differentiable (by simp)) hf hi hb ht.2 q).fderiv]
    exact (primitive_bound hB hi (fun s hs p => (hb s hs p).2) ht.2 q).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro p q
    exact (hC' t ht p q).trans (mul_le_mul_of_nonneg_right hcl (Real.rpow_nonneg (td_nonneg _ _) _))

end ColdSheet.Three.BeforeTime
