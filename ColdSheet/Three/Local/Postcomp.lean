/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The derivative argument is adapted from
../quintic/inputs/openai-math/lean/OAI/Geometry/WeakMTW/Analysis/CurveComposition.lean.
OpenAI, Apache License 2.0 (see ../Soft/LICENSE.apache-2.0). The source has no file header.
Here both the domain of smoothness and the Banach target can be noncompact.
-/
import ColdSheet.Three.Soft.CurveComposition
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set Filter Metric OAI.WeakMTWGlobalSupport.SmoothCurveComposition
open scoped Topology ContDiff
namespace ColdSheet.Three.Local

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V}

def mapsIn (K : Type) [TopologicalSpace K] (S : Set V) : Set C(K,V) :=
  {u | ∀ t, u t ∈ S}

def post (f : V → W) (u : C(K,V)) : C(K,W) := by
  classical
  exact if h : Continuous (f ∘ u) then ⟨f ∘ u,h⟩ else 0

theorem post_apply {f : V → W} (hf : ContinuousOn f S)
    {u : C(K,V)} (hu : u ∈ mapsIn K S) (t : K) : post f u t = f (u t) := by
  have h := hf.comp_continuous u.continuous hu
  rw [post, dif_pos h]
  rfl

theorem mapsIn_open (ho : IsOpen S) : IsOpen (mapsIn K S) := by
  refine Metric.isOpen_iff.mpr fun u hu => ?_
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range u.continuous).exists_thickening_subset_open ho
    (range_subset_iff.mpr hu)
  refine ⟨δ,hδ,fun v hv t => hsub (mem_thickening_iff.mpr ⟨u t,mem_range_self t,?_⟩)⟩
  exact (ContinuousMap.dist_apply_le_dist t).trans_lt hv

theorem post_hasFDeriv {f : V → W} (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    {u : C(K,V)} (hu : u ∈ mapsIn K S) :
    HasFDerivAt (post f) (pointwiseOperator (post (fderiv ℝ f) u)) u := by
  have hfd := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf
  have hr := isCompact_range u.continuous
  obtain ⟨d,hd,hsub⟩ := hr.exists_thickening_subset_open ho (range_subset_iff.mpr hu)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have huc := hr.uniformContinuousAt_of_continuousAt (fderiv ℝ f) (fun x hx =>
    hfd.2.continuousOn.continuousAt (ho.mem_nhds (range_subset_iff.mpr hu hx)))
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_uniformity_dist.mp huc
  filter_upwards [ball_mem_nhds (0 : C(K,V)) (lt_min hd hδ)] with h hh
  have hhδ := mem_ball_zero_iff.mp hh
  have hud (t : K) {z} (hz : dist z (u t) ≤ ‖h‖) : z ∈ S :=
    hsub (mem_thickening_iff.mpr ⟨u t,mem_range_self t,hz.trans_lt (lt_min_iff.mp hhδ).1⟩)
  have hs : u+h ∈ mapsIn K S := fun t => hud t (by
    rw [ContinuousMap.add_apply,dist_eq_norm,add_sub_cancel_left]
    exact h.norm_coe_le_norm _)
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  simp only [ContinuousMap.sub_apply,pointwiseOperator_apply,pointwiseLinear_apply,
    post_apply hf.continuousOn hs,post_apply hf.continuousOn hu,post_apply hfd.2.continuousOn hu,
    ContinuousMap.add_apply]
  have hzd {z : V} (hz : z ∈ segment ℝ (u t) (u t+h t)) : dist z (u t) ≤ ‖h‖ := by
    rw [dist_eq_norm]
    refine (norm_sub_le_of_mem_segment hz).trans ?_
    rw [add_sub_cancel_left]
    exact h.norm_coe_le_norm _
  have hd' : ∀ z ∈ segment ℝ (u t) (u t+h t),
      HasFDerivWithinAt (fun z => f z - (fderiv ℝ f (u t)) z)
        (fderiv ℝ f z - fderiv ℝ f (u t)) (segment ℝ (u t) (u t+h t)) z :=
    fun z hz => ((hfd.1.differentiableAt (ho.mem_nhds (hud t (hzd hz)))).hasFDerivAt.sub
      (fderiv ℝ f (u t)).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ (u t) (u t+h t), ‖fderiv ℝ f z - fderiv ℝ f (u t)‖ ≤ ε := by
    intro z hz
    have hv : dist (fderiv ℝ f (u t)) (fderiv ℝ f z) < ε :=
      hδf (show (u t, z) ∈ {p : V × V | dist p.1 p.2 < δ} from
        (dist_comm _ _).trans_lt ((hzd hz).trans_lt (lt_min_iff.mp hhδ).2)) (mem_range_self t)
    rw [← dist_eq_norm,dist_comm]
    exact hv.le
  have hm := (convex_segment (u t) (u t + h t)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd' hb (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [map_add,add_sub_cancel_left, show f (u t + h t) -
    (fderiv ℝ f (u t) (u t) + fderiv ℝ f (u t) (h t)) -
    (f (u t) - fderiv ℝ f (u t) (u t)) =
    f (u t + h t) - f (u t) - fderiv ℝ f (u t) (h t) by abel] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le)

theorem post_smooth {f : V → W} (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (post (K := K) f) (mapsIn K S) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing W with
  | zero =>
    refine contDiffOn_zero.mpr fun u hu => ?_
    exact (post_hasFDeriv ho hf hu).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (mapsIn_open ho)]
    refine ⟨fun u hu => (post_hasFDeriv ho hf hu).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf
    let A : C(K,V →L[ℝ] W) →L[ℝ] (C(K,V) →L[ℝ] C(K,W)) := pointwiseOperator
    have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K,V →L[ℝ] W))
      (F := C(K,V) →L[ℝ] C(K,W)) (n := (n:WithTop ℕ∞)) A
    have h : ContDiffOn ℝ n (fun u : C(K,V) => A (post (fderiv ℝ f) u)) (mapsIn K S) :=
      hc.comp_contDiffOn (ih hd.2)
    exact h.congr (fun u hu => (post_hasFDeriv ho hf hu).fderiv)

end ColdSheet.Three.Local
