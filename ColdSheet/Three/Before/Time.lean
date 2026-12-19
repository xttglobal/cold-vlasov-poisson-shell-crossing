/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Differentiation of a smooth sheet in the label, including the initial face -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three

variable {T : ℝ} {f : ℝ → Field} {K : Field} {φ : Potential} {X : Sheet}

lemma slice_smooth (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (f t) := by
  exact hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

lemma continuousOn_label_derivative
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ (f z.1) z.2) (Ico 0 T ×ˢ univ) := by
  have hd := hf.continuousOn_fderivWithin ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
    (by simp)
  refine (hd.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_
  rintro ⟨t,q⟩ hz
  have h1 := (hf.differentiableOn (by simp) (t,q) hz).hasFDerivWithinAt
  exact (h1.comp_hasFDerivAt q (hasFDerivAt_prodMk_right t q)
    (Eventually.of_forall (fun _ => ⟨hz.1, mem_univ _⟩))).fderiv

lemma SmoothSheet.continuous_A (h : SmoothSheet K φ X (Ico 0 T)) :
    ContinuousOn (Function.uncurry (A X)) (Ico 0 T ×ˢ univ) :=
  continuousOn_label_derivative h.2.2.1

lemma SmoothSheet.continuous_DV (h : SmoothSheet K φ X (Ico 0 T)) :
    ContinuousOn (Function.uncurry (DV X)) (Ico 0 T ×ˢ univ) :=
  continuousOn_label_derivative h.2.2.2.1

lemma smooth_interior (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (q : E) : ContDiffAt ℝ ∞ (Function.uncurry f) (t,q) :=
  hf.contDiffAt (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) univ_mem)

/-- Differentiation in time commutes with differentiation in a fixed label
direction. Only the value of the time derivative at t is needed. -/
lemma label_time_derivative
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) {g : Field}
    (hd : ∀ p, HasDerivAt (fun s => f s p) (g p) t) (q v : E) :
    HasDerivAt (fun s => fderiv ℝ (f s) q v) (fderiv ℝ g q v) t := by
  let D := fderiv ℝ (Function.uncurry f)
  have hD : DifferentiableAt ℝ D (t,q) :=
    ((smooth_interior hf ht q).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : g = (fun p => D (t,p) (1,0)) := by
    funext p
    have hh := ((smooth_interior hf ht p).differentiableAt (by simp)).hasFDerivAt
    have h' : HasDerivAt (fun s => f s p) (D (t,p) (1,0)) t :=
      hh.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p)) rfl
    exact (hd p).unique h'
  have hgv : fderiv ℝ g q v = fderiv ℝ D (t,q) (0,v) (1,0) := by
    have hq : HasFDerivAt (fun p => D (t,p))
        ((fderiv ℝ D (t,q)).comp (ContinuousLinearMap.inr ℝ ℝ E)) q :=
      hD.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)
    rw [hg, (hq.clm_apply (hasFDerivAt_const (1,0) q)).fderiv]
    simp
  have htD : HasDerivAt (fun s => D (s,q)) (fderiv ℝ D (t,q) (1,0)) t :=
    hD.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))
  have htv := htD.clm_apply (hasDerivAt_const t (0,v))
  have hs : fderiv ℝ D (t,q) (0,v) (1,0) = fderiv ℝ D (t,q) (1,0) (0,v) :=
    (contDiffAt_infty.mp (smooth_interior hf ht q) 2).isSymmSndFDerivAt (by simp) _ _
  rw [hgv, hs]
  refine (htv.congr_deriv (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs'
  have hh := ((smooth_interior hf hs' q).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : Mat => L v) (hh.comp q (hasFDerivAt_prodMk_right s q)).fderiv

end ColdSheet.Three
