/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Inherit
import ColdSheet.Three.Geometry.ChordInverse
import ColdSheet.Three.Sheet.Mixture
import ColdSheet.Three.Sheet.WindowData

/-! # Closure of the crossing class under the convergence of Section 7 -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Limit
variable {R X : Sheet} {φ : Potential} {K : Field} {Z : ℕ → Sheet} {T : ℝ} {w : Window}

theorem class_limit (hτ : 0 < w.τ) (hc : Classical K φ R (Ico 0 w.τ)) (hi : Inputs R w.τ)
    (hs : 0 ≤ w.start) (hη : 0 ≤ w.η) (hr : Regularity X (Icc 0 T))
    (hz : Converges Z X T) (hm : ∀ n, MapClass R (Z n) w T) :
    MapClass R X w T := by
  have h0 := hm 0
  have hu : w.interval T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  have hα := h0.2.2
  refine ⟨h0.1,Sheet.regularity_mono hr hu,hα.1,hα.2.1,hα.2.2.1,?_,?_⟩
  · intro q
    apply le_of_tendsto ((hz.gradient ⟨hs,h0.1.1⟩ q).sub tendsto_const_nhds).norm
    exact Eventually.of_forall fun n => (hm n).2.2.2.2.2.1 q
  intro s h
  have h₁ := hu h
  have hd (n) := (hm n).2.2.2.2.2.2 s h
  refine ⟨(hd 0).1,?_,?_,?_,?_⟩
  · apply Sheet.two_sup_le
    intro p q
    have ht := ((hz.position h₁ p).sub (tendsto_const_nhds (x := R.x w.τ p))).norm.add
      ((hz.gradient h₁ q).sub (tendsto_const_nhds (x := A R w.τ q))).norm
    apply le_of_tendsto ht
    exact Eventually.of_forall fun n => Sheet.class_errors (Geometry.endpoint_periodic hτ hc hi).1
      hi.2.2.1 (Geometry.endpoint_continuous hτ hi).1 (hm n) h p q
  · have hl : LipschitzWith ⟨w.η,hη⟩ (X.v s - R.v w.τ) := by
      apply LipschitzWith.of_dist_le_mul
      intro p q
      rw [dist_eq_norm,dist_eq_norm]
      apply le_of_tendsto (((hz.speed h₁ p).sub tendsto_const_nhds).sub
        ((hz.speed h₁ q).sub tendsto_const_nhds)).norm
      exact Eventually.of_forall fun n => Geometry.class_velocity hτ hc hi rfl (hm n) h p q
    filter_upwards [Sheet.velocity_diff_ae hr.2.2.2 h₁] with q hq
    have hdiff := (hq.hasFDerivAt.sub (hi.2.2.2.1 q).hasFDerivAt).fderiv
    unfold DV
    rw [← hdiff]
    exact norm_fderiv_le_of_lipschitz ℝ hl
  · intro p q
    apply le_of_tendsto ((hz.gradient h₁ p).sub (hz.gradient h₁ q)).norm
    exact Eventually.of_forall fun n => (hd n).2.2.2.1 p q
  · intro u hu' q
    apply le_of_tendsto ((hz.speed h₁ q).sub (hz.speed (hu hu') q)).norm
    exact Eventually.of_forall fun n => (hd n).2.2.2.2 u hu' q

end ColdSheet.Three.Limit
