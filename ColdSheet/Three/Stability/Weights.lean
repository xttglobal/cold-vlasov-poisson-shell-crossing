/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.CountForce
import ColdSheet.Three.Sheet.Primitive
import ColdSheet.Three.Sheet.WindowData

/-! # Primitives and changes of regularisation on a subinterval -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Stability
open Sheet
variable {K : Field} {χ φ : Potential} {a r t T ε e B : ℝ} {X : Sheet}

theorem smooth_eq (h : SmoothSheet K φ X (Icc 0 T))
    (ha : 0 ≤ a) (ht : t ≤ T) : SheetEq K X (Icc a t) := by
  intro q
  have hi : ∀ᵐ s ∂volume.restrict (Icc a t), s ∈ Ioo a t := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi] with s hs
  have hst : s ∈ Ioo 0 T := ⟨ha.trans_lt hs.1,hs.2.trans_le ht⟩
  have he := h.2.2.2.2 s (Ioo_subset_Icc_self hst) q
  exact ⟨he.1,he.2.hasDerivAt (Icc_mem_nhds hst.1 hst.2)⟩

lemma weighted_integrable (hk : Continuous K) (hx : Regularity X (Icc a t)) (q : E) :
    Integrable (fun z => cut t r z.1 • K (separation X q z)) (windowMeasure (Icc a t)) := by
  rw [window_restrict]
  have hc : ContinuousOn (fun z : ℝ × E => cut t r z.1 • K (separation X q z)) (Icc a t ×ˢ cube) :=
    ((cut_lip _ _).continuous.comp continuous_fst).continuousOn.smul
      (hk.comp_continuousOn (continuous_separation hx q))
  exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_cube)

theorem primitive (hk : Continuous K) (hx : Regularity X (Icc a t)) (he : SheetEq K X (Icc a t))
    (hr : r ∈ Icc a t) (q : E) :
    weighted K X (Icc a t) (cut t r) q = X.x t q - ((t-r) • X.v a q + X.x r q) := by
  have hi := weighted_integrable (r := r) hk hx q
  have hfi := hi.integral_prod_left
  have h (s : ℝ) : (∫ p, cut t r s • K (separation X q (s,p)) ∂dq) =
      cut t r s • F K (X.x s) q :=
    integral_smul (μ := dq) (cut t r s) (fun p => K (X.x s q - X.x s p))
  unfold weighted windowMeasure
  rw [integral_prod _ hi]
  simp_rw [h] at hfi ⊢
  exact weighted_primitive hx he hr q hfi

theorem weighted_gap (hε : 0 < ε) (he : 0 < e) (hs : SoftBounds K χ)
    (hx : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (ht : t ≤ T) (hr : r ∈ Icc a t) (q : E)
    (hb : (∫ z, ‖Limit.pairKernel (softened K χ ε) X q z -
       Limit.pairKernel (softened K χ e) X q z‖ ∂labelsTime T) ≤ B) :
    ‖weighted (softened K χ ε) X (Icc a t) (cut t r) q -
      weighted (softened K χ e) X (Icc a t) (cut t r) q‖ ≤ (t-r)*B := by
  have hsub : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha ht
  have hm : windowMeasure (Icc a t) ≤ labelsTime T :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  let f := fun u => Limit.pairKernel (softened K χ u) X q
  have hi (u : ℝ) (hu : 0 < u) : Integrable (f u) (labelsTime T) := by
    change Integrable (f u) (windowMeasure (Icc 0 T))
    rw [window_restrict]
    exact ((hs.1 _ hu).continuous.comp_continuousOn (continuous_separation hx q)).integrableOn_compact
      (isCompact_Icc.prod isCompact_cube)
  have hid := ((hi ε hε).sub (hi e he)).norm
  have hlen := sub_nonneg.mpr hr.2
  have hh : ∀ᵐ z ∂windowMeasure (Icc a t), z.1 ∈ Icc a t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hw (u : ℝ) (hu : 0 < u) := weighted_integrable (r := r) (hs.1 _ hu).continuous
    (regularity_mono hx hsub) q
  unfold weighted
  rw [← integral_sub (hw ε hε) (hw e he)]
  refine (norm_integral_le_of_norm_le ((hid.mono_measure hm).const_mul (t-r)) ?_).trans ?_
  · filter_upwards [hh] with z hz
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg
      (show 0 ≤ cut t r z.1 from le_min (sub_nonneg.mpr hz.2) hlen)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_mono_measure hm
      (Eventually.of_forall fun _ => norm_nonneg _) hid).trans hb) hlen

end ColdSheet.Three.Stability
