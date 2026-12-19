/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapShift
import ColdSheet.Three.Early.BootstrapSmooth
import ColdSheet.Three.Stability.Weights

/-! # Differentiating the increment primitive in the label

The weighted force can first be integrated in time. The derivative of
this integral only needs a bound on the product of the compact time
interval and a closed ball about the observation point. -/
noncomputable section
open Set MeasureTheory Filter Function Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Early
open Geometry Sheet

variable {Γ χ φ : Potential} {K : Field} {Y : Sheet} {T ε a t r : ℝ} {w : Window}

private lemma integrated_label {f : ℝ → Field}
    (hT : 0 < T) (h : ContDiffOn ℝ ∞ (uncurry f) (Icc 0 T ×ˢ univ))
    (ha : 0 ≤ a) (ht : t ≤ T) {b : ℝ → ℝ} (hb : Continuous b) (q v : E) :
    (∫ z in Icc a t, b z • fderiv ℝ (f z) q v) =
      fderiv ℝ (fun p => ∫ z in Icc a t, b z • f z p) q v := by
  have hsub := Icc_subset_Icc ha ht
  have hc : ContinuousOn (fun z : ℝ × E => b z.1 • f z.1 z.2) (Icc 0 T ×ˢ univ) :=
    (hb.comp continuous_fst).continuousOn.smul h.continuousOn
  have hd : ContinuousOn (fun z : ℝ × E => b z.1 • fderiv ℝ (f z.1) z.2) (Icc 0 T ×ˢ univ) :=
    (hb.comp continuous_fst).continuousOn.smul (closed_label hT h).continuousOn
  have hi (x : E) : IntegrableOn (fun z => b z • f z x) (Icc a t) :=
    (hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun z => (z,x)) (Icc a t) (Icc 0 T ×ˢ univ) from
        fun _ hz => ⟨hsub hz,mem_univ _⟩)).integrableOn_compact isCompact_Icc
  have hdq : IntegrableOn (fun z => b z • fderiv ℝ (f z) q) (Icc a t) :=
    (hd.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun z => (z,q)) (Icc a t) (Icc 0 T ×ˢ univ) from
        fun _ hz => ⟨hsub hz,mem_univ _⟩)).integrableOn_compact isCompact_Icc
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall q 1)).exists_bound_of_continuousOn
    (hd.mono (prod_mono hsub (subset_univ _)))
  have hder : HasFDerivAt (fun p => ∫ z in Icc a t, b z • f z p)
      (∫ z in Icc a t, b z • fderiv ℝ (f z) q) q := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun p z => b z • f z p) (F' := fun p z => b z • fderiv ℝ (f z) p)
      (μ := volume.restrict (Icc a t)) (bound := fun _ => M)
      (closedBall_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun p => (hi p).aestronglyMeasurable) (hi q)
      hdq.aestronglyMeasurable ?_ (integrable_const _) ?_
    · exact (ae_restrict_mem measurableSet_Icc).mono fun z hz p hp => hM (z,p) ⟨hz,hp⟩
    · exact (ae_restrict_mem measurableSet_Icc).mono fun z hz p _ =>
        ((closed_slice h (hsub hz)).differentiable (by simp) p).hasFDerivAt.const_smul (b z)
  rw [hder.fderiv]
  let L : Mat →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  exact (L.integral_comp_comm hdq)

def direction (Y : Sheet) (v : E) (s : ℝ) (p : E) := A Y s p v

theorem direction_primitive (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hT : 0 < T) (hy : SoftSheet K χ ε φ Y T) (ha : 0 ≤ w.start) (ht : t ≤ T)
    (hx : Regularity Y (w.interval t)) (hr : r ∈ w.interval t) (q v : E) :
    linearForce (softened K χ ε) Y (direction Y v) w t (cut t r) q =
      A Y t q v - ((t-r) • DV Y w.start q v + A Y r q v) := by
  let H := softened K χ ε
  have hf := closed_force hT hy
  have hsub : w.interval t ⊆ Icc 0 T := Icc_subset_Icc ha ht
  have hforce (p : E) : IntegrableOn (fun z => cut t r z • F H (Y.x z) p) (w.interval t) := by
    have hc : ContinuousOn (fun z => F H (Y.x z) p) (w.interval t) :=
      hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (show MapsTo (fun z => (z,p)) (w.interval t) (Icc 0 T ×ˢ univ) from
          fun _ hz => ⟨hsub hz,mem_univ _⟩)
    exact ((cut_lip _ _).continuous.continuousOn.smul hc).integrableOn_compact isCompact_Icc
  have hprim : (fun p => ∫ z in w.interval t, cut t r z • F H (Y.x z) p) =
      fun p => Y.x t p - ((t-r) • Y.v w.start p + Y.x r p) :=
    funext fun p => weighted_primitive hx (Stability.smooth_eq hy ha ht) hr p (hforce p)
  have hB := softBounds hg hχ
  obtain ⟨C,_,hb⟩ := scale_bounds hg.2.1 hB
  obtain ⟨hd,_,hb'⟩ := hb ε he
  have h₁ := integrated_label (f := fun z => F H (Y.x z)) hT hf ha ht
    (cut_lip t r).continuous q v
  unfold linearForce
  refine Eq.trans (integral_congr_ae ?_) (h₁.trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact congrArg (cut t r z • ·) (translated_gradient (hB.1 ε he.1)
      (softened_periodic hg.2.1 χ ε) hd hb' he.1
      (closed_slice hy.2.2.1 (hsub hz)) (hy.2.1 z (hsub hz)).1 q v)
  · have hv := ((closed_slice hy.2.2.2.1 (hsub (left_mem_Icc.mpr (hr.1.trans hr.2)))).differentiable
      (by simp) q).hasFDerivAt
    have hx' (s) (hs : s ∈ w.interval t) := (hx.2.1 s hs q).hasFDerivAt
    have hd' := (hx' t (right_mem_Icc.mpr (hr.1.trans hr.2))).sub
      ((hv.const_smul (t-r)).add (hx' r hr))
    change fderiv ℝ (fun p => ∫ z in w.interval t, cut t r z • F H (Y.x z) p) q v = _
    rw [hprim]
    exact congrArg (fun D : Mat => D v) hd'.fderiv

end ColdSheet.Three.Early
