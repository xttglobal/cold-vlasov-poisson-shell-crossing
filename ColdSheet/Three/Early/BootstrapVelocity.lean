/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapPrimitive

/-! # Velocity derivative increments from the unweighted linear integral -/
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff Topology
namespace ColdSheet.Three.Early
open Geometry

variable {Γ χ φ : Potential} {K : Field} {Y : Sheet}
  {w : Window} {ε T t D : ℝ}

private lemma closed_label_curve {f : ℝ → Field}
    (hT : 0 < T) (hf : ContDiffOn ℝ ∞ (uncurry f) (Icc 0 T ×ˢ univ))
    (hs : 0 ≤ w.start) (ht : t ≤ T) (q v : E) :
    ContinuousOn (fun z => fderiv ℝ (f z) q v) (w.interval t) := by
  have hm : MapsTo (fun z => (z,q)) (w.interval t) (Icc 0 T ×ˢ univ) :=
    fun _ hz => ⟨Icc_subset_Icc hs ht hz,mem_univ _⟩
  exact ((closed_label hT hf).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hm).clm_apply continuousOn_const

theorem velocity_direction (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hT : 0 < T) (hy : SoftSheet K χ ε φ Y T) (hs : 0 ≤ w.start) (ht : t ∈ Icc w.start T)
    (q v : E) :
    linearForce (softened K χ ε) Y (direction Y v) w t (fun _ => 1) q =
      (DV Y t q - DV Y w.start q) v := by
  let H := softened K χ ε
  have hsub : w.interval t ⊆ Icc 0 T := Icc_subset_Icc hs ht.2
  have hi : IntervalIntegrable (fun z => fderiv ℝ (F H (Y.x z)) q v) volume w.start t :=
    (closed_label_curve (f := fun z => F H (Y.x z)) hT (closed_force hT hy)
      hs ht.2 q v).intervalIntegrable_of_Icc ht.1
  have h := soft_ico hy
  have hd (z) (hz : z ∈ Ioo w.start t) :
      HasDerivAt (fun s => DV Y s q v) (fderiv ℝ (F H (Y.x z)) q v) z := by
    have hz' : z ∈ Ioo 0 T := ⟨hs.trans_lt hz.1,hz.2.trans_le ht.2⟩
    exact label_time_derivative h.2.2.2.1 hz' (fun p =>
      (h.2.2.2.2 z (Ioo_subset_Ico_self hz') p).2.hasDerivAt (Ico_mem_nhds hz'.1 hz'.2)) q v
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (closed_label_curve hT hy.2.2.2.1 hs ht.2 q v) hd hi
  rw [intervalIntegral.integral_of_le ht.1,restrict_Ioc_eq_restrict_Icc] at hft
  have hB := softBounds hg hχ
  obtain ⟨_,_,hb⟩ := scale_bounds hg.2.1 hB
  obtain ⟨hd',_,hb'⟩ := hb ε he
  unfold linearForce
  refine Eq.trans (integral_congr_ae ?_) hft
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  simp only [one_smul]
  exact translated_gradient (hB.1 ε he.1) (softened_periodic hg.2.1 χ ε) hd' hb' he.1
    (closed_slice hy.2.2.1 (hsub hz)) (hy.2.1 z (hsub hz)).1 q v

theorem dv_of_size (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hT : 0 < T) (hy : SoftSheet K χ ε φ Y T) (hs : 0 ≤ w.start) (ht : t ∈ Icc w.start T)
    (hD : 0 ≤ D) (hsize : ∀ q v, ‖v‖ = 1 →
      ‖linearForce (softened K χ ε) Y (direction Y v) w t (fun _ => 1) q‖ ≤ D) :
    ∀ q, ‖DV Y t q - DV Y w.start q‖ ≤ D := by
  intro q
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hD
  intro v hv
  rw [← velocity_direction hg hχ he hT hy hs ht]
  exact hsize q v hv

end ColdSheet.Three.Early
