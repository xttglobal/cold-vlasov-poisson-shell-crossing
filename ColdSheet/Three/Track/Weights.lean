/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Envelope
import ColdSheet.Three.Track.Estimate
import ColdSheet.Three.Density.Phase

/-! The deformation error can use at most half the model's determinant floor. -/
noncomputable section
open Set Real Filter
open scoped ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ φ : Potential} {K : Field} {U M R κ g u δ : ℝ}

lemma preserve_floor {L P : Mat} (hM : 1 ≤ M) (hr : 0 < R)
    (hR : ∀ A B : Mat, ‖A‖ ≤ 2*M → ‖B‖ ≤ 2*M →
      |Geometry.jac A - Geometry.jac B| ≤ R * ‖A-B‖)
    (hP : ‖P‖ ≤ M) (hu : u ≤ 1) (hu' : R*u ≤ κ*g) (he : ‖L-P‖ ≤ u)
    (hp : 2*κ*g ≤ Geometry.jac P) : ‖L‖ ≤ 2*M ∧ κ*g ≤ Geometry.jac L := by
  have hL : ‖L‖ ≤ 2*M := (norm_le_norm_sub_add L P).trans
    ((add_le_add (he.trans (hu.trans hM)) hP).trans_eq (two_mul _).symm)
  have h := (hR L P hL (hP.trans (by linarith only [hM]))).trans
    ((mul_le_mul_of_nonneg_left he hr.le).trans hu')
  exact ⟨hL,by linarith only [(abs_le.mp h).1,hp]⟩

theorem comparison_weights (hg : IsGreen Γ K) (hφ : Datum φ) (i : Fin 3)
    (hδ : 0 < δ) (hM : 1 ≤ M) (hk : 0 < κ) (hU : 0 < U) :
    ∀ᶠ l : ℕ in atTop, ∀ a ∈ Ioc 0 U, ∃ u z : ℝ → ℝ,
      ContinuousOn u (Icc 0 a) ∧ ContinuousOn z (Icc 0 a) ∧
      (∀ s ∈ Icc 0 a, 0 < u s ∧ u s ≤ 1/(log l)^2 ∧ 0 ≤ z s ∧ z s ≤ 1 ∧
        HasDerivAt u (z s) s) ∧
      ∀ {Y : Sheet} {t : ℝ}, Classical K (wave φ i δ l) Y (Ico 0 t) → t ≤ a →
      ∀ P : ℝ → E → Mat,
        (∀ s ∈ Ico 0 t, ∀ q, ‖P s q‖ ≤ M ∧
          2*κ*(1/(log l)^2 + (a-s)) ≤ Geometry.jac (P s q)) →
        (∀ s ∈ Icc 0 t, ∀ p, ‖A Y s p - P s p‖ ≤ u s) →
        ∀ s ∈ Ioo 0 t, κ*(1/(log l)^2 + (a-s)) ≤ 1 →
        ∀ (B : E → Mat) (Z : Field), (∀ q, ‖B q‖ ≤ M) →
        (∀ q j k, residual (P s q) (B q) j k = 0) →
        Periodic3 Z → ContDiff ℝ ∞ Z → (∀ q, ‖fderiv ℝ Z q - B q‖ ≤ M/l) →
        HolderBound B (1/2) ((2+2*π)*M*l) → ∀ q, ∃ w, HasDerivAt z w s ∧
          ‖accelDeriv K Y s q - B q‖ ≤ w := by
  obtain ⟨R,hr,hR⟩ := Geometry.jac_lip (2*M)
  obtain ⟨C,hC,hacc⟩ := acceleration_estimate hg hφ i hδ hM hk hU
  let ζ := min 1 (min κ (κ/R))
  have hζ : 0 < ζ := lt_min one_pos (lt_min hk (div_pos hk hr))
  filter_upwards [make_envelope hU hC hζ,hacc,log_two_scale 1 one_pos] with l henv hacc' hscale
  obtain ⟨hl,hη,hη',_,_⟩ := hscale
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  intro a ha
  obtain ⟨u,z,hu,hz,he⟩ := henv a ha
  have hu' (s) (hs : s ∈ Icc 0 a) : u s ≤ 1/(log l)^2 :=
    (he s hs).2.1.trans (mul_le_of_le_one_left hη.le (min_le_left _ _))
  refine ⟨u,z,hu,hz,fun s hs => ⟨(one_div_pos.mpr hl').trans_le (he s hs).1,
    hu' s hs,(he s hs).2.2.1,(he s hs).2.2.2.1,(he s hs).2.2.2.2.1⟩,?_⟩
  intro Y t hY ht P hP hclose
  have hf (s) (hs : s ∈ Ico 0 t) (p) : ‖A Y s p‖ ≤ 2*M ∧
      κ*(1/(log l)^2 + (a-s)) ≤ J Y s p ∧ 1/(l:ℝ) ≤ J Y s p := by
    have hsa : s ∈ Icc 0 a := ⟨hs.1,hs.2.le.trans ht⟩
    have he' := he s hsa
    have hgap : 1/(log l)^2 ≤ 1/(log l)^2 + (a-s) :=
      le_add_of_nonneg_right (sub_nonneg.mpr hsa.2)
    have h₁ := mul_le_mul_of_nonneg_left hgap hk.le
    have h₂ : R*u s ≤ κ*(1/(log l)^2 + (a-s)) := by
      have hle : ζ ≤ κ/R := (min_le_right _ _).trans (min_le_right _ _)
      refine (mul_le_mul_of_nonneg_left he'.2.1 hr.le).trans ?_
      rw [← mul_assoc,mul_comm R]
      exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mp hle) hη.le).trans h₁
    have h₃ := preserve_floor hM hr hR (hP s hs p).1 ((hu' s hsa).trans hη') h₂
      (hclose s (Ico_subset_Icc_self hs) p) (hP s hs p).2
    have hle : ζ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨h₃.1,h₃.2,he'.1.trans (he'.2.1.trans
      ((mul_le_mul_of_nonneg_right hle hη.le).trans (h₁.trans h₃.2)))⟩
  have hb (s) (hs : s ∈ Ico 0 t) (p) : ‖A Y s p‖ ≤ 2*M ∧
      κ*(t-s) ≤ J Y s p ∧ 1/(l:ℝ) ≤ J Y s p :=
    ⟨(hf s hs p).1,(mul_le_mul_of_nonneg_left (by linarith only [ht,hη]) hk.le).trans
      (hf s hs p).2.1,(hf s hs p).2.2⟩
  intro s hs hg' B Z hB hres hper hc htest hhold q
  have hst : s ∈ Ico 0 t := ⟨hs.1.le,hs.2⟩
  have hsa : s ∈ Icc 0 a := ⟨hs.1.le,hs.2.le.trans ht⟩
  obtain ⟨w,hw,hw'⟩ := (he s hsa).2.2.2.2.2
  exact ⟨w,hw,(hacc' hY (ht.trans ha.2) hb s hst _ _ (P s) B Z
    (add_pos_of_pos_of_nonneg hη (sub_nonneg.mpr hsa.2)) hg' (he s hsa).1
    (fun p => (hf s hst p).2.1) (hclose s (Ioo_subset_Icc_self hs))
    (fun p => (hP s hst p).1) hB hres hper hc htest hhold q).trans hw'⟩

end ColdSheet.Three.Density.Track
