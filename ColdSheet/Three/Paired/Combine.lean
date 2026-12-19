/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Transport
import ColdSheet.Three.Paired.Terms
import ColdSheet.Three.Paired.Overlap

/-! Cost accounting for the two local coordinate changes. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry.Paired

variable {i : Fin 3} {o p q : E} {X Y : Sheet} {w : Window} {t R δ c D α β : ℝ}
    {e₁ e₂ g k : Z → ℝ} {A B : Z → E}

structure Charge (w : Window) (t : ℝ) (f : Z → ℝ) : Prop where
  per : Spatial w t f
  int : Integrable f (winMeasure w t)
  nn : ∀ z, 0 ≤ f z

lemma Charge.mul (hg : Charge w t g) (hα : 0 ≤ α) :
    Charge w t (fun z => α*g z) := by
  refine ⟨?_, hg.int.const_mul _, fun z => mul_nonneg hα (hg.nn z)⟩
  exact fun s hs u v he => congrArg (α * ·) (hg.per s hs u v he)

lemma Charge.add (hg : Charge w t g) (hk : Charge w t k) :
    Charge w t (fun z => g z + k z) := by
  refine ⟨?_, hg.int.add hk.int, fun z => add_nonneg (hg.nn z) (hk.nn z)⟩
  exact fun s hs u v he => congrArg₂ (· + ·) (hg.per s hs u v he) (hk.per s hs u v he)

lemma domain_cylinder (hR : R ≤ 1/4) :
    domain Y w t o R δ p ⊆ cylinder w t o :=
  fun z hz => ⟨hz.1,tile_in (hz.2.1.trans_le (hR.trans (by norm_num)))⟩

lemma chart_integral (hy : MapClass X Y w t) (hb : Bounds i Y w t o R δ c D)
    (hδ : 0 < δ) (hc : 0 < c) (hR : R ≤ 1/4) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : Spatial w t A) (hi : Integrable A (winMeasure w t))
    (hs : ∀ z ∈ cylinder w t o, A z ≠ 0 → z ∈ domain Y w t o R δ p)
    (hB : Spatial w t B) (hi' : Integrable B (winMeasure w t))
    (hs' : ∀ z ∈ cylinder w t o, B z ≠ 0 → z ∈ domain Y w t o R δ q)
    (h₁ : Charge w t e₁) (h₂ : Charge w t e₂) (hg : Charge w t g) (hk : Charge w t k)
    (hleft : ∀ z ∈ domain Y w t o R δ p, chart i Y p z ∉ chart i Y q '' domain Y w t o R δ q →
      ‖A z‖ ≤ α*e₁ z)
    (hright : ∀ z ∈ domain Y w t o R δ q, chart i Y q z ∉ chart i Y p '' domain Y w t o R δ p →
      ‖B z‖ ≤ α*e₂ z)
    (hpair : ∀ z ∈ domain Y w t o R δ p, ∀ y ∈ domain Y w t o R δ q,
      chart i Y p z = chart i Y q y →
      ‖A z - (det (derivative i Y p z) / det (derivative i Y q y)) • B y‖ ≤ α*g z + β*k z) :
    ‖(∫ z, A z ∂winMeasure w t) - ∫ z, B z ∂winMeasure w t‖ ≤
      α*((∫ z, e₁ z ∂winMeasure w t) + (∫ z, e₂ z ∂winMeasure w t) +
        ∫ z, g z ∂winMeasure w t) + β*(∫ z, k z ∂winMeasure w t) := by
  have hm := (domain_open hy o R δ p).measurableSet
  have hm' := (domain_open hy o R δ q).measurableSet
  have hsub : domain Y w t o R δ p ⊆ cylinder w t o := domain_cylinder hR
  have hsub' : domain Y w t o R δ q ⊆ cylinder w t o := domain_cylinder hR
  obtain ⟨hIA,hEA⟩ := local_integral hA hi hsub hm hs
  obtain ⟨hIB,hEB⟩ := local_integral hB hi' hsub' hm' hs'
  have hcost := (hg.mul hα).add (hk.mul hβ)
  have hL := (h₁.mul hα).add hcost
  have hQ := h₂.mul hα
  obtain ⟨hIL,hEL⟩ := local_charge hL.per hL.int hsub hL.nn
  obtain ⟨hIQ,hEQ⟩ := local_charge hQ.per hQ.int hsub' hQ.nn
  rw [← hEA, ← hEB]
  refine (transport hm hm'
    (fun z hz => (chart_strict hy i p z hz.1).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (chart_strict hy i q z hz.1).hasFDerivAt.hasFDerivWithinAt)
    (hb.injOn hδ p) (hb.injOn hδ q) (hb.det_pos hδ hc p) (hb.det_pos hδ hc q)
    hIA hIB hIL hIQ (fun z _ => hQ.nn z)
    (fun z hz hx => (hleft z hz hx).trans (le_add_of_nonneg_right (hcost.nn z)))
    hright (fun z hz y hy he => (hpair z hz y hy he).trans
      (le_add_of_nonneg_left ((h₁.mul hα).nn z)))).trans ?_
  apply (add_le_add hEL hEQ).trans
  rw [integral_add (h₁.mul hα).int hcost.int,
    integral_add (hg.mul hα).int (hk.mul hβ).int]
  simp only [integral_const_mul]
  exact le_of_eq (by ring)

end ColdSheet.Three.Geometry.Paired
