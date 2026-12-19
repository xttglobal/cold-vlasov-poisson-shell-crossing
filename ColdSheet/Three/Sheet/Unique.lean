/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Contraction
import ColdSheet.Three.Regular
import ColdSheet.Three.Volume
import Mathlib.Analysis.Calculus.Rademacher

/-! # Passing from control of relative displacements to equality of lifts -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace ColdSheet.Three.Sheet

variable {X Y : Sheet} {T U : ℝ} {K : Field} {φ : Potential}

theorem velocity_ac (h : LipVelocity X (Icc 0 T)) (q : E) {u : ℝ} (hu : u ∈ Icc 0 T) :
    AbsolutelyContinuousOnInterval (fun t => X.v t q) 0 u := by
  obtain ⟨L,hL,h⟩ := h
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨L,hL⟩)
  rw [uIcc_of_le hu.1]
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [dist_eq_norm, Real.dist_eq]
  change ‖X.v s q - X.v t q‖ ≤ L * |s - t|
  simpa only [td_self, add_zero] using h s (Icc_subset_Icc_right hu.2 hs)
    t (Icc_subset_Icc_right hu.2 ht) q q

/-- An invisible translation has zero acceleration. The exceptional times
may depend on q. No Fubini theorem for singular forces is needed here. -/
theorem agree_of_pair (hX : RegularSheet K φ X T) (hY : RegularSheet K φ Y U)
    {u : ℝ} (hx : u ∈ Icc 0 T) (hy : u ∈ Icc 0 U)
    (hp : ∀ t ∈ Icc 0 u, ∀ p q, pair X Y t p q = 0) :
    ∀ t ∈ Icc 0 u, Y.x t = X.x t ∧ Y.v t = X.v t := by
  have xv : ∀ t ∈ Icc 0 u, Y.v t = X.v t := by
    intro t ht
    funext q
    have h := (velocity_ac hY.2.1.2.2.2 q hy).fun_sub (velocity_ac hX.2.1.2.2.2 q hx)
    have hd : ∀ᵐ z : ℝ, z ∈ uIcc 0 u → HasDerivAt (fun r => Y.v r q - X.v r q) 0 z := by
      rw [uIcc_of_le hx.1, ← ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) (hX.2.2.2 q),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hy.2) (hY.2.2.2 q)]
        with z hz hzX hzY
      have he : F K (Y.x z) q = F K (X.x z) q := by
        unfold F
        exact integral_congr_ae (Eventually.of_forall fun p => congrArg K (sub_eq_zero.mp (hp z hz q p)))
      have d := hzY.2.fun_sub hzX.2
      rwa [he, sub_self] at d
    obtain ⟨C,hC⟩ := h.const_of_ae_hasDerivAt_zero hd
    rw [uIcc_of_le hx.1] at hC
    have h0 := hC 0 (left_mem_Icc.mpr hx.1)
    rw [hY.1.2, hX.1.2, sub_self] at h0
    exact sub_eq_zero.mp ((hC t ht).trans h0.symm)
  intro t ht
  refine ⟨?_, xv t ht⟩
  funext q
  have hd : ∀ z ∈ Icc 0 u, HasDerivWithinAt (fun r => Y.x r q - X.x r q) 0 (Icc 0 u) z := by
    intro z hz
    have dx := (hX.2.1.1 z (Icc_subset_Icc_right hx.2 hz)).2.2 q
    have dy := (hY.2.1.1 z (Icc_subset_Icc_right hy.2 hz)).2.2 q
    have d := (dy.mono (Icc_subset_Icc_right hy.2)).fun_sub (dx.mono (Icc_subset_Icc_right hx.2))
    rwa [xv z hz, sub_self] at d
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun _ _ => norm_zero.le) t ht
  rw [hY.1.1, hX.1.1, sub_self, sub_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem velocity_diff_ae {I : Set ℝ} (h : LipVelocity X I) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ q ∂dq, DifferentiableAt ℝ (X.v t) q := by
  obtain ⟨L,hL,hl⟩ := h
  have hLip : LipschitzWith ⟨L,hL⟩ (X.v t) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hb := hl t ht t ht p q
    rw [sub_self, abs_zero, zero_add] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (td_le_norm_sub p q) hL)
  exact dq_ac.ae_le hLip.ae_differentiableAt

/-- Pass label Lipschitz bounds on increments to the essential derivative bound. -/
theorem oscillation_of_increments {τ η : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ)
    (h : LipVelocity X (Icc 0 T))
    (hincr : ∀ s ∈ Ico τ T, ∀ᶠ t in 𝓝[>] s, ∀ p q,
      ‖(X.v t p - X.v s p) - (X.v t q - X.v s q)‖ ≤ η * td p q) :
    Oscillation X τ T η := by
  intro s hs δ hδ
  filter_upwards [hincr s hs, self_mem_nhdsWithin,
    (nhdsWithin_le_nhds (s := Ioi s)) (gt_mem_nhds hs.2)] with t ht hst htT
  have hs0 := hτ.trans hs.1
  have hLip : LipschitzWith ⟨η,hη⟩ (fun p => X.v t p - X.v s p) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (ht p q).trans (mul_le_mul_of_nonneg_left (td_le_norm_sub p q) hη)
  filter_upwards [velocity_diff_ae h ⟨hs0,hs.2.le⟩,
    velocity_diff_ae h (show t ∈ Icc 0 T from ⟨hs0.trans (le_of_lt hst),le_of_lt htT⟩)] with q hq hq'
  unfold DV
  rw [← fderiv_fun_sub hq' hq]
  exact (norm_fderiv_le_of_lipschitz ℝ hLip).trans (le_add_of_nonneg_right hδ.le)

/-- Continuous induction in the terminal time. The only comparison input
concerns pairs above the current displacement scale. -/
theorem unique_of_far {η : ℝ} (hX : RegularSheet K φ X T)
    (hOsc : Oscillation X (tStar K φ) T η)
    (hfar : ∀ U : ℝ, 0 ≤ U → U ≤ T → ∀ Y, RegularSheet K φ Y U →
      Oscillation Y (tStar K φ) U η → ∀ s ∈ Ico 0 U, (∀ t ∈ Icc 0 s, Y.x t = X.x t) →
      ∀ᶠ u in 𝓝[>] s, ∃ α : ℝ → ℝ, (∀ t ∈ Icc s u, α t ∈ Icc (0 : ℝ) 1) ∧ Far X Y α s u) :
    SheetUnique K φ X T η := by
  refine ⟨hOsc, ?_⟩
  intro U hU hUT Y hY hOY
  let S := {t | Y.x t = X.x t}
  change Icc 0 U ⊆ S
  have hs : IsClosed (S ∩ Icc 0 U) := by
    rw [inter_comm]
    have hc {Z : Sheet} {V : ℝ} (hz : RegularSheet K φ Z V) : ContinuousOn Z.x (Icc 0 V) :=
      continuousOn_pi.mpr fun q t ht => ((hz.2.1.1 t ht).2.2 q).continuousWithinAt
    exact isClosed_Icc.isClosed_eq (hc hY) ((hc hX).mono (Icc_subset_Icc_right hUT))
  refine hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (hY.1.1.trans hX.1.1.symm) ?_
  intro s hs' he
  obtain ⟨C,hC,hinc⟩ := pair_increment hX.2.1 hY.2.1 hUT
  have hsmall : ∀ᶠ u in 𝓝[>] s, C * Real.sqrt (u-s) < 1/2 := by
    have hc : Continuous (fun u => C * Real.sqrt (u-s)) :=
      continuous_const.mul (continuous_id.sub continuous_const).sqrt
    exact (hc.continuousWithinAt (s := Ioi s) (x := s)).eventually
      (gt_mem_nhds (by simp : C * Real.sqrt (s-s) < 1/2))
  change ∀ᶠ u in 𝓝[>] s, Y.x u = X.x u
  filter_upwards [hfar U hU hUT Y hY hOY s hs' he, hsmall, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hs'.2), nhdsWithin_le_nhds (gt_mem_nhds (lt_add_one s))]
    with u hu hsm hsu huU hub
  obtain ⟨α,hα,hfar'⟩ := hu
  have hu0 : 0 ≤ u := hs'.1.trans (le_of_lt hsu)
  have huU' : u ≤ U := le_of_lt huU
  have hrel := pair_zero_of_far (he (right_mem_Icc.mpr hs'.1)) hα hC
    (sub_le_iff_le_add'.mpr (le_of_lt hub)) hsm.le
    (fun t ht r hr => hinc t ⟨hs'.1.trans ht.1,ht.2.trans huU'⟩ r ⟨hs'.1.trans hr.1,hr.2⟩) hfar'
  have hpair : ∀ t ∈ Icc 0 u, ∀ p q, pair X Y t p q = 0 := by
    intro t ht p q
    rcases le_total s t with h | h
    · exact hrel t ⟨h,ht.2⟩ p q
    · have heq : Y.x t = X.x t := he ⟨ht.1,h⟩
      rw [pair, heq, sub_self]
  exact (agree_of_pair hX hY ⟨hu0,huU'.trans hUT⟩ ⟨hu0,huU'⟩ hpair u ⟨hu0,le_rfl⟩).1

end ColdSheet.Three.Sheet
