/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Weights
import ColdSheet.Three.Regular

/-! # Integrating the equation against the increment weight
The primitive along a trajectory is
  min (t-z) (t-r) • V(z) + X(max z r).
Its two velocity terms cancel on the right of r. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace ColdSheet.Three.Sheet

variable {a t r : ℝ} {X : Sheet} {K : Field}

private lemma project_integral {G H : ℝ → E} (hat : a ≤ t)
    (hi : IntegrableOn H (Icc a t))
    (hc : ∀ L : E →L[ℝ] ℝ, AbsolutelyContinuousOnInterval (fun z => L (G z)) a t)
    (hd : ∀ᵐ z ∂volume.restrict (Icc a t), HasDerivAt G (H z) z) :
    (∫ z in Icc a t, H z) = G t - G a := by
  ext i
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change L (∫ z in Icc a t, H z) = L (G t - G a)
  rw [← L.integral_comp_comm hi, map_sub]
  have h := (hc L).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hat, restrict_Ioc_eq_restrict_Icc] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hd] with z hz
  exact (L.hasFDerivAt.comp_hasDerivAt z hz).deriv.symm

private def prim (t r : ℝ) (X : Sheet) (q : E) (z : ℝ) :=
  cut t r z • X.v z q + X.x (max z r) q

private lemma prim_ac (hx : Regularity X (Icc a t)) (hr : r ∈ Icc a t)
    (q : E) (L : E →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun z => L (prim t r X q z)) a t := by
  have hat := hr.1.trans hr.2
  obtain ⟨M,hM,hl⟩ := hx.2.2.2
  have hv : LipschitzOnWith ⟨M,hM⟩ (fun z => X.v z q) (Icc a t) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz v hv => ?_
    rw [dist_eq_norm,Real.dist_eq]
    change _ ≤ M * |z-v|
    simpa only [td_self,add_zero] using hl z hz v hv q q
  obtain ⟨B,hB⟩ := position_lip_time hx
  have hpos := (hB q).comp (LipschitzWith.id.max_const r).lipschitzOnWith
    (show MapsTo (fun z => max z r) (Icc a t) (Icc a t) from
      fun _ hz => ⟨hz.1.trans (le_max_left _ _),max_le hz.2 hr.2⟩)
  have h1 := L.lipschitz.comp_lipschitzOnWith hv
  have h2 := L.lipschitz.comp_lipschitzOnWith hpos
  rw [← uIcc_of_le hat] at h1 h2
  simp only [prim,map_add,map_smul]
  exact ((cut_lip t r).lipschitzOnWith.absolutelyContinuousOnInterval.fun_smul
    h1.absolutelyContinuousOnInterval).fun_add h2.absolutelyContinuousOnInterval

private lemma prim_deriv (hx : Regularity X (Icc a t)) (he : SheetEq K X (Icc a t))
    (r : ℝ) (q : E) :
    ∀ᵐ z ∂volume.restrict (Icc a t),
      HasDerivAt (prim t r X q) (cut t r z • F K (X.x z) q) z := by
  have hi : ∀ᵐ z ∂volume.restrict (Icc a t), z ∈ Ioo a t := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [he q,hi,(volume.restrict (Icc a t)).ae_ne r] with z hz hz' hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hc : HasDerivAt (fun v => (t-r) • X.v v q + X.x r q)
        ((t-r) • F K (X.x z) q) z := (hz.2.const_smul (t-r)).add_const _
    rw [cut,min_eq_right (sub_le_sub_left h.le _)]
    apply hc.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    rw [prim,cut,min_eq_right (sub_le_sub_left (le_of_lt hy) _),max_eq_right (le_of_lt hy)]
  · have hd := ((hx.1 z (Ioo_subset_Icc_self hz')).2.2 q).hasDerivAt (Icc_mem_nhds hz'.1 hz'.2)
    have hc := (((hasDerivAt_id' z).const_sub t).smul hz.2).add hd
    rw [cut,min_eq_left (sub_le_sub_left h.le _)]
    refine (hc.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [neg_smul, one_smul]
      abel
    · filter_upwards [lt_mem_nhds h] with y hy
      rw [prim,cut,min_eq_left (sub_le_sub_left (le_of_lt hy) _),max_eq_left (le_of_lt hy)]
      rfl

theorem weighted_primitive (hx : Regularity X (Icc a t)) (he : SheetEq K X (Icc a t))
    (hr : r ∈ Icc a t) (q : E)
    (hi : IntegrableOn (fun z => cut t r z • F K (X.x z) q) (Icc a t)) :
    (∫ z in Icc a t, cut t r z • F K (X.x z) q) =
      X.x t q - ((t-r) • X.v a q + X.x r q) := by
  have h := project_integral (hr.1.trans hr.2) hi (prim_ac hx hr q) (prim_deriv hx he r q)
  simpa only [prim,cut,sub_self,min_eq_left (sub_nonneg.mpr hr.2),zero_smul,zero_add,
    max_eq_left hr.2,max_eq_right hr.1,min_eq_right (sub_le_sub_left hr.1 t)] using h

end ColdSheet.Three.Sheet
