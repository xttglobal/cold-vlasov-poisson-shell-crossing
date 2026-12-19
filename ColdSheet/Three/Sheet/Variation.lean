/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Contraction
import ColdSheet.Three.Regular
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # The variation formula for the softened force
Apply the mean value inequality directly on the segment of two lifts.
This needs only one-dimensional differentiation under the integral. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Sheet

def mix (X Y : Sheet) (a : ℝ) : Sheet where
  x t := X.x t + a • (Y.x t - X.x t)
  v t := X.v t + a • (Y.v t - X.v t)

def windowMeasure (I : Set ℝ) : Measure (ℝ × E) := (volume.restrict I).prod dq
def separation (X : Sheet) (q : E) (z : ℝ × E) := X.x z.1 q - X.x z.1 z.2
def weighted (K : Field) (X : Sheet) (I : Set ℝ) (f : ℝ → ℝ) (q : E) :=
  ∫ z, f z.1 • K (separation X q z) ∂windowMeasure I

theorem window_restrict (I : Set ℝ) :
    windowMeasure I = ((volume : Measure ℝ).prod dq).restrict (I ×ˢ cube) := by
  rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_mem_cube]
  rfl

theorem continuous_separation {X : Sheet} {a b : ℝ} (hX : Regularity X (Icc a b)) (q : E) :
    ContinuousOn (separation X q) (Icc a b ×ˢ cube) := by
  have hx := regularity_continuousOn_x hX
  exact (hx.comp (continuousOn_fst.prodMk continuousOn_const)
    (fun _ h => ⟨h.1, mem_univ _⟩)).sub (hx.mono (prod_mono_right (subset_univ _)))

private theorem vary_integral {a b : ℝ} {A B : ℝ × E → E} {K : Field} {f : ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b ×ˢ cube)) (hB : ContinuousOn B (Icc a b ×ˢ cube))
    (hK : ContDiff ℝ ∞ K) (hf : Continuous f) (l : ℝ) :
    let G := fun x (z : ℝ × E) => f z.1 • K (A z + x • B z)
    let H := fun x (z : ℝ × E) => f z.1 • fderiv ℝ K (A z + x • B z) (B z)
    Integrable (H l) (windowMeasure (Icc a b)) ∧
      HasDerivAt (fun x : ℝ => ∫ z, G x z ∂windowMeasure (Icc a b))
        (∫ z, H l z ∂windowMeasure (Icc a b)) l := by
  intro G H
  let S := Icc a b ×ˢ cube
  let μ := windowMeasure (Icc a b)
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    (((volume : Measure ℝ).restrict (Icc a b)).prod dq))
  have hS : IsCompact S := isCompact_Icc.prod isCompact_cube
  have hGin (x : ℝ) : Integrable (G x) μ := by
    have hc : ContinuousOn (G x) S :=
      (hf.comp continuous_fst).continuousOn.smul
        (hK.continuous.comp_continuousOn (hA.add ((continuousOn_const (c := x)).smul hB)))
    rw [show μ = _ from window_restrict (Icc a b)]
    exact hc.integrableOn_compact hS
  let J := Icc (l-1) (l+1)
  have hH : ContinuousOn (Function.uncurry H) (J ×ˢ S) := by
    have h1 := hA.comp (continuousOn_snd (s := J ×ˢ S)) (fun _ h => h.2)
    have h2 := hB.comp (continuousOn_snd (s := J ×ˢ S)) (fun _ h => h.2)
    exact (hf.comp (continuous_fst.comp continuous_snd)).continuousOn.smul
      ((hK.continuous_fderiv_apply (by simp)).comp_continuousOn
        ((h1.add (continuousOn_fst.smul h2)).prodMk h2))
  have hl : J ∈ 𝓝 l := Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
  have hHin : Integrable (H l) μ := by
    have hc : ContinuousOn (H l) S :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨mem_of_mem_nhds hl,h⟩)
    rw [show μ = _ from window_restrict (Icc a b)]
    exact hc.integrableOn_compact hS
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hH
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := H)
    (μ := μ) (bound := fun _ => C) hl
    (Eventually.of_forall fun x => (hGin x).aestronglyMeasurable)
    (hGin l) hHin.aestronglyMeasurable ?_ (integrable_const _) ?_
  · have hmem : ∀ᵐ z ∂μ, z ∈ S := by
      rw [show μ = _ from window_restrict (Icc a b)]
      exact ae_restrict_mem hS.measurableSet
    exact hmem.mono fun z hz x hx => hC (x,z) ⟨hx,hz⟩
  · refine Eventually.of_forall fun z x _ => ?_
    have hline : HasDerivAt (fun y : ℝ => A z + y • B z) (B z) x := by
      simpa only [one_smul] using ((hasDerivAt_id' x).smul_const (B z)).const_add (A z)
    exact (((hK.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x hline).const_smul (f z.1)

theorem weighted_deriv {X Y : Sheet} {w : Window} {t : ℝ} {K : Field} {f : ℝ → ℝ}
    (hX : Regularity X (w.interval t)) (hY : Regularity Y (w.interval t))
    (hK : ContDiff ℝ ∞ K) (hf : Continuous f) (q : E) (l : ℝ) :
    HasDerivAt (fun x => weighted K (mix X Y x) (w.interval t) f q)
      (linearForce K (mix X Y l) (Y.x - X.x) w t f q) l := by
  let B := fun z : ℝ × E => separation Y q z - separation X q z
  have hB : ContinuousOn B (w.interval t ×ˢ cube) :=
    (continuous_separation hY q).sub (continuous_separation hX q)
  have hv := vary_integral (continuous_separation hX q) hB hK hf l
  have he (x : ℝ) (z : ℝ × E) :
      separation (mix X Y x) q z = separation X q z + x • B z := by
    simp only [mix, separation, B, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    module
  have hb (s : ℝ) (p : E) : (Y.x - X.x) s q - (Y.x - X.x) s p = B (s,p) := by
    simp only [Pi.sub_apply, B, separation]
    abel
  unfold weighted
  simp_rw [he]
  refine hv.2.congr_deriv ?_
  rw [windowMeasure, integral_prod _ hv.1, linearForce]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    dsimp only
    rw [hb, ← he]
    rfl)

end ColdSheet.Three.Sheet
