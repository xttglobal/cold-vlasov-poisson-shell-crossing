/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The derivative argument is adapted from
../quintic/inputs/openai-math/lean/OAI/Geometry/WeakMTW/Analysis/CurveComposition.lean.
OpenAI, Apache License 2.0 (see ../Soft/LICENSE.apache-2.0). The source has no file header.
-/
import ColdSheet.Three.Local.Postcomp

/-! # Smooth substitution on curves in a convex set
A compact range in the subtype gives a uniform remainder estimate, including
curves which meet the initial time face. -/
noncomputable section
open Set Filter Metric OAI.WeakMTWGlobalSupport.SmoothCurveComposition
open scoped Topology ContDiff
namespace ColdSheet.Three.Approx
open Local
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set V}

lemma near_range_subtype {U : K → S} (hU : Continuous U) {f : V → W} (hf : ContinuousOn f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t (z : S), dist (U t) z < δ → dist (f (U t)) (f z) < ε := by
  have hc := (isCompact_range hU).uniformContinuousAt_of_continuousAt
    (S.restrict f) (fun _ _ => hf.restrict.continuousAt) (dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hδf⟩ := mem_uniformity_dist.mp hc
  refine ⟨δ,hδ,fun t z h => ?_⟩
  exact hδf (show (U t,z) ∈ {p : S × S | dist p.1 p.2 < δ} from h)
    (show U t ∈ range U from mem_range_self t)

lemma post_deriv {f : V → W} (hs : Convex ℝ S) (hd : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) {u : C(K,V)} (hu : u ∈ mapsIn K S) :
    HasFDerivWithinAt (post f) (pointwiseOperator (post (fderivWithin ℝ f S) u))
      (mapsIn K S) u := by
  have hdf := (contDiffOn_infty_iff_fderivWithin hd).mp hf
  let U : K → S := fun t => ⟨u t,hu t⟩
  have hU : Continuous U := u.continuous.subtype_mk _
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hδf⟩ := near_range_subtype hU hdf.2.continuousOn hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hδ)]
    with v hv hv'
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr ?_
  intro t
  simp only [ContinuousMap.sub_apply,pointwiseOperator_apply,pointwiseLinear_apply,
    post_apply hf.continuousOn hv,post_apply hf.continuousOn hu,post_apply hdf.2.continuousOn hu]
  have hsub := hs.segment_subset (hu t) (hv t)
  have hb (z) (hz : z ∈ segment ℝ (u t) (v t)) :
      ‖fderivWithin ℝ f S z - fderivWithin ℝ f S (u t)‖ ≤ ε := by
    have hdist : dist (U t) (⟨z,hsub hz⟩ : S) < δ := by
      change dist (u t) z < δ
      rw [dist_comm,dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hz).trans_lt
        (((v-u).norm_coe_le_norm t).trans_lt (by rwa [← dist_eq_norm]))
    have hh : dist (fderivWithin ℝ f S (u t)) (fderivWithin ℝ f S z) < ε :=
      hδf t ⟨z,hsub hz⟩ hdist
    rw [← dist_eq_norm,dist_comm]; exact hh.le
  exact ((convex_segment (u t) (v t)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hdf.1 z (hsub hz)).hasFDerivWithinAt).mono hsub) hb
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm t) hε.le)

theorem post_smooth_convex {f : V → W} (hs : Convex ℝ S) (hd : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (post (K := K) f) (mapsIn K S) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing W with
  | zero =>
    exact contDiffOn_zero.mpr fun u hu => (post_deriv hs hd hf hu).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro u hu
    refine ⟨mapsIn K S,by rw [insert_eq_of_mem hu]; exact self_mem_nhdsWithin,
      by simp,_,fun _ hv => post_deriv hs hd hf hv,?_⟩
    have hdf := (contDiffOn_infty_iff_fderivWithin hd).mp hf
    let A : C(K,V →L[ℝ] W) →L[ℝ] (C(K,V) →L[ℝ] C(K,W)) := pointwiseOperator
    exact A.contDiff.comp_contDiffOn (ih hdf.2)

end ColdSheet.Three.Approx
