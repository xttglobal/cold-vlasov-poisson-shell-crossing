/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Maximal
import ColdSheet.Three.Geometry.Single
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Limit.Rate
import ColdSheet.Three.Marginal
import ColdSheet.Three.Sheet.Unique

/-! # Geometry of the limit

Classical agreement only uses the position error. A uniform Lipschitz bound
on velocity differences survives the limit even when the derivatives do not.
The determinant on a chord between two singular matrices then contradicts
strict transversality. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Limit
variable {K : Field} {φ : Potential} {τ T η : ℝ} {R X : Sheet} {Z : ℕ → Sheet} {w : Window}

theorem classical_limit (hτ : 0 < τ) (hT : τ ≤ T) (hc : Classical K φ R (Ico 0 τ))
    (hr : Regularity X (Icc 0 T)) (hz : Converges Z X T)
    (hearly : ∀ t ∈ Ico 0 τ, ∀ q, Tendsto (fun n => (Z n).x t q) atTop (𝓝 (R.x t q))) :
    Classical K φ X (Ico 0 τ) := by
  have hsub : Ico 0 τ ⊆ Icc 0 T := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hT)
  have he (t) (ht : t ∈ Ico 0 τ) : X.x t = R.x t := funext fun q =>
    tendsto_nhds_unique (hz.position (hsub ht) q) (hearly t ht q)
  refine hc.congr_interval hτ ?_
  intro t ht
  refine ⟨he t ht, funext fun q => ?_⟩
  have hd := ((hr.1 t (hsub ht)).2.2 q).mono hsub
  have hd' : HasDerivWithinAt (fun s => X.x s q) (R.v t q) (Ico 0 τ) t :=
    ((hc.1.2.1 t ht).2.2 q).congr_of_mem (fun s hs => congrFun (he s hs) q) ht
  have hu := uniqueDiffOn_Ico _ _ t ht
  exact (hd.derivWithin hu).symm.trans (hd'.derivWithin hu)

lemma velocity_limit (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ)
    (hw : w.τ = τ) (hs : w.start ≤ τ)
    (hz : Converges Z X T) (hm : ∀ n, MapClass R (Z n) w T)
    {s} (ht : s ∈ Icc τ T) (p q : E) :
    ‖(X.v s - R.v τ) p - (X.v s - R.v τ) q‖ ≤ w.η * ‖p-q‖ := by
  have ht' : s ∈ Icc 0 T := ⟨hτ.le.trans ht.1, ht.2⟩
  apply le_of_tendsto (((hz.speed ht' p).sub tendsto_const_nhds).sub
    ((hz.speed ht' q).sub tendsto_const_nhds)).norm
  exact Eventually.of_forall fun n =>
    Geometry.class_velocity hτ hc hi hw (hm n) ⟨hs.trans ht.1,ht.2⟩ p q

theorem oscillation_limit (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ)
    (hw : w.τ = τ) (hs : w.start ≤ τ) (hη : 0 ≤ η) (hsmall : 2*w.η ≤ η)
    (hr : Regularity X (Icc 0 T)) (hz : Converges Z X T) (hm : ∀ n, MapClass R (Z n) w T) :
    Oscillation X τ T η := by
  apply Sheet.oscillation_of_increments hη hτ.le hr.2.2.2
  intro s hs'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hs'.2)] with t hst ht
  have htc : t ∈ Icc τ T := ⟨hs'.1.trans (le_of_lt hst),le_of_lt ht⟩
  have hsc : s ∈ Icc τ T := Ico_subset_Icc_self hs'
  have hper : Periodic3 (fun p => X.v t p - X.v s p) := fun p q he =>
    congrArg₂ (· - ·) ((hr.1 t ⟨hτ.le.trans htc.1, htc.2⟩).2.1 _ _ he)
      ((hr.1 s ⟨hτ.le.trans hsc.1, hsc.2⟩).2.1 _ _ he)
  refine Geometry.periodic_lip hper ?_
  intro p q
  have hb := norm_sub_le _ _ |>.trans
    (add_le_add (velocity_limit hτ hc hi hw hs hz hm htc p q)
      (velocity_limit hτ hc hi hw hs hz hm hsc p q))
  rw [← add_mul,← two_mul] at hb
  refine le_trans (le_of_eq ?_) (hb.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)))
  simp only [Pi.sub_apply]
  congr 1
  abel

theorem regular_marginals (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {X : Sheet} {Z : ℕ → Sheet} {w : Window} {T : ℝ},
      w.τ = τ → w.start ≤ τ → w.C₀ * w.h ≤ κ → w.η ≤ κ →
      Classical K φ X (Ico 0 τ) → Regularity X (Icc 0 T) → Converges Z X T →
      (∀ n, MapClass R (Z n) w T) →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), spatial (law X t) ≪ torusVolume := by
  obtain ⟨κ,hκ,htube⟩ := Geometry.transverse_tube hτ hc hi
  refine ⟨κ,hκ,?_⟩
  intro X Z w T hw hs hsmall hη hcl hr hz hm
  apply spatial_ac_of_subsingleton hr
  intro q
  have hlate {s} (h : s ∈ Icc 0 T ∧ J X s q = 0) : s ∈ Icc τ T :=
    ⟨le_of_not_gt fun he => (hcl.2 s ⟨h.1.1,he⟩ q).ne' h.2,h.1.2⟩
  have hsub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ.le
  have hclose {s} (h : s ∈ Icc τ T) : ‖A X s q - A R τ q‖ ≤ κ := by
    apply le_of_tendsto ((hz.gradient (hsub h) q).sub tendsto_const_nhds).norm
    exact Eventually.of_forall fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((Geometry.class_close hτ hc hi hw (hm n) ⟨hs.trans h.1,h.2⟩ q).trans hsmall)
  have hno {u v : ℝ} (hu : u ∈ Icc 0 T ∧ J X u q = 0)
      (hv : v ∈ Icc 0 T ∧ J X v q = 0) (huv : u < v) : False := by
    have hstep := Geometry.gradient_step (X := X) (W := R.v τ) (convex_Icc _ _)
      (hlate hu) (hlate hv) (fun r hr' q' => ((hr.1 r (hsub hr')).2.2 q').mono hsub)
      (hr.2.1 u hu.1) (hr.2.1 v hv.1) hi.2.2.2.1 hκ.le
      (fun _ ht p q' => (velocity_limit hτ hc hi hw hs hz hm ht p q').trans
        (mul_le_mul_of_nonneg_right hη (norm_nonneg _))) q
    rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr huv)] at hstep
    exact Geometry.segment_no_return (B₀ := DV R τ q) (sub_pos.mpr huv)
      (fun M V hM hV => htube q _ M V (hclose (hlate hu)) hM hV hu.2)
      (hclose (hlate hu)) (hclose (hlate hv)) hstep (hu.2.trans hv.2.symm)
  exact fun _ hu _ hv => le_antisymm (le_of_not_gt (hno hv hu)) (le_of_not_gt (hno hu hv))

end ColdSheet.Three.Limit
