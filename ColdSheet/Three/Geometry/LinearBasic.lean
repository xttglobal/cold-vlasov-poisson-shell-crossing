/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import ColdSheet.Three.Regular
import Mathlib.MeasureTheory.Integral.Prod

/-! # The linear operator as an integral on time and labels -/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field}
  {w : Window} {f : ℝ → ℝ} {t ε b B B' : ℝ}

def linearTerm (D : E → Mat) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (q : E)
    (z : ℝ × E) : E :=
  f z.1 • D (Y.x z.1 q - Y.x z.1 z.2) (U z.1 q - U z.1 z.2)

def winMeasure (w : Window) (t : ℝ) := (volume.restrict (w.interval t)).prod dq

def lin (D : E → Mat) (Y : Sheet) (U : ℝ → Field) (w : Window) (t : ℝ)
    (f : ℝ → ℝ) (q : E) : E :=
  ∫ z, linearTerm D Y U f q z ∂winMeasure w t

lemma term_integrable (h : LinearData K χ X Y U w f t ε b B B')
    {D : E → Mat} (hD : Continuous D) (q : E) :
    Integrable (linearTerm D Y U f q) (winMeasure w t) := by
  obtain ⟨_,_,_,_,hy,_,hu,_,hf,_,_⟩ := h
  let S := w.interval t ×ˢ cube
  have hY := regularity_continuousOn_x hy.2.1
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono_right (subset_univ _)
  have hmap : MapsTo (fun z : ℝ × E => (z.1,q)) S (w.interval t ×ˢ univ) :=
    fun z hz => ⟨hz.1,mem_univ _⟩
  have hc : ContinuousOn (fun z : ℝ × E => (z.1,q)) S :=
    (continuous_fst.prodMk continuous_const).continuousOn
  have hy' := (hY.comp hc hmap).sub (hY.mono hsub)
  have hu' := (hu.comp hc hmap).sub (hu.mono hsub)
  have hf' : ContinuousOn (fun z : ℝ × E => f z.1) S :=
    hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have ht : ContinuousOn (linearTerm D Y U f q) S :=
    hf'.smul ((hD.comp_continuousOn hy').clm_apply hu')
  have hh : IntegrableOn (linearTerm D Y U f q) S (volume.prod dq) :=
    ht.integrableOn_compact (isCompact_Icc.prod isCompact_cube)
  unfold IntegrableOn S at hh
  rwa [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube] at hh

lemma linearForce_eq (h : LinearData K χ X Y U w f t ε b B B') {G : Field}
    (hg : Continuous (fderiv ℝ G)) (q : E) :
    linearForce G Y U w t f q = lin (fderiv ℝ G) Y U w t f q := by
  unfold lin
  rw [winMeasure, integral_prod _ (term_integrable h hg q)]
  simp only [linearForce,linearTerm, integral_smul]

lemma lin_sub (h : LinearData K χ X Y U w f t ε b B B') {D F : E → Mat}
    (hd : Continuous D) (hf : Continuous F) (q : E) :
    lin (D-F) Y U w t f q = lin D Y U w t f q - lin F Y U w t f q := by
  unfold lin
  rw [← integral_sub (term_integrable h hd q) (term_integrable h hf q)]
  simp only [linearTerm, Pi.sub_apply, sub_apply, smul_sub]

lemma lin_difference (h : LinearData K χ X Y U w f t ε b B B') {D : E → Mat}
    (hd : Continuous D) {p q : E} {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ s ∈ w.interval t, ∀ u, ‖linearTerm D Y U f p (s,u) -
      linearTerm D Y U f q (s,u)‖ ≤ R) :
    ‖lin D Y U w t f p - lin D Y U w t f q‖ ≤ R * w.h := by
  unfold lin
  rw [← integral_sub (term_integrable h hd p) (term_integrable h hd q)]
  rw [winMeasure, integral_prod (fun z => linearTerm D Y U f p z - linearTerm D Y U f q z)
    ((term_integrable h hd p).sub (term_integrable h hd q))]
  have hy := h.2.2.2.2.1
  refine (norm_setIntegral_le_of_norm_le_const (C := R)
    (show volume (w.interval t) < ⊤ from isCompact_Icc.measure_lt_top)
    (fun s hs => ?_)).trans ?_
  · simpa using norm_integral_le_of_norm_le_const (μ := dq)
      (f := fun u => linearTerm D Y U f p (s,u) - linearTerm D Y U f q (s,u))
      (Eventually.of_forall (hb s hs))
  · refine mul_le_mul_of_nonneg_left ?_ hR
    rw [Window.interval, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hy.1.1)]
    have h1 := hy.1.2
    unfold Window.start
    linarith only [h1]

def powerWeight (w : Window) (t : ℝ) (f : ℝ → ℝ) (d : ℝ) : ℝ :=
  ⨆ s : w.interval t, |f s| * d ^ w.α s

lemma weight_bound (h : LinearData K χ X Y U w f t ε b B B')
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) {s} (hs : s ∈ w.interval t) :
    |f s| * d ^ w.α s ≤ powerWeight w t f d := by
  obtain ⟨_,_,_,_,hy,_,_,_,hf,hft,_⟩ := h
  have hb (u : w.interval t) : |f u| * d ^ w.α u ≤ w.h := by
    have hu := (hy.2.2.2.2.2.2 u u.property).1.1
    have ha := Real.rpow_le_one hd hd1 (hy.2.2.2.1.le.trans hu)
    have h1 := hf.dist_le_mul u u.property t (right_mem_Icc.mpr hy.1.1)
    rw [hft,dist_zero_right,Real.norm_eq_abs,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr u.property.2)] at h1
    simp only [NNReal.coe_one,one_mul] at h1
    refine (mul_le_of_le_one_right (abs_nonneg _) ha).trans (h1.trans ?_)
    have h2 := u.property.1
    have h3 := hy.1.2
    unfold Window.start at h2
    linarith only [h2,h3]
  exact le_ciSup (f := fun u : w.interval t => |f u| * d ^ w.α u)
    ⟨w.h,forall_mem_range.mpr hb⟩ ⟨s,hs⟩

lemma powerWeight_nonneg (w : Window) (t : ℝ) (f : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ powerWeight w t f d :=
  Real.iSup_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hd _)

lemma weight_le_Λ (w : Window) (t : ℝ) (f : ℝ → ℝ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    powerWeight w t f d ≤ Λ w t f d :=
  le_mul_of_one_le_right (powerWeight_nonneg w t f hd)
    (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (Real.log_nonpos hd hd1)))

end ColdSheet.Three.Geometry
