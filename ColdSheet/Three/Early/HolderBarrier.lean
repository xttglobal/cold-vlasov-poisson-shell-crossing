/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Compare

/-! # Propagation of first label differences

For fixed labels compare the trajectories given by the deformations
applied to all unit vectors. Taking their supremum recovers the operator
norm at each time. -/
noncomputable section
open Set Metric Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Early

variable {K : Field} {φ : Potential} {Y : Sheet} {S T a δ : ℝ}

private lemma direction_continuous {g : ℝ → Field}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (Ico 0 T ×ˢ univ))
    (hST : S < T) (p : E) :
    ContinuousOn (uncurry (fun t v => fderiv ℝ (g t) p v))
      (Icc 0 S ×ˢ sphere (0:E) 1) := by
  have hm : MapsTo (fun z : ℝ × E => (z.1,p)) (Icc 0 S ×ˢ sphere (0:E) 1)
      (Ico 0 T ×ˢ univ) := fun _ hz => ⟨Icc_subset_Ico_right hST hz.1,mem_univ _⟩
  exact ((continuousOn_label_derivative hg).comp
    (continuous_fst.prodMk continuous_const).continuousOn hm).clm_apply continuous_snd.continuousOn

private lemma sphere_bound {P Q : Mat} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v ∈ sphere (0:E) 1, ‖P v - Q v‖ ≤ b) : ‖P-Q‖ ≤ b :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hb fun v hv =>
    h v (mem_sphere_zero_iff_norm.mpr hv)

theorem gradient_barrier (hy : SmoothSheet K φ Y (Ico 0 T)) (hST : S < T)
    (hδ : 0 < δ) (ha : 0 < a) (p q : E)
    (h0 : ‖DV Y 0 p - DV Y 0 q‖ ≤ a * δ / 4)
    (hf : ∀ t ∈ Ioo 0 S, ‖A Y t p - A Y t q‖ ≤ major δ a t →
      ‖fderiv ℝ (F K (Y.x t)) p - fderiv ℝ (F K (Y.x t)) q‖ ≤ a^2 * major δ a t)
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    ‖A Y t p - A Y t q‖ ≤ major δ a t ∧ ‖DV Y t p - DV Y t q‖ ≤ a * major δ a t := by
  let x := fun t v => A Y t p v - A Y t q v
  let v := fun t w => DV Y t p w - DV Y t q w
  let f := fun t w => fderiv ℝ (F K (Y.x t)) p w - fderiv ℝ (F K (Y.x t)) q w
  let U := sphere (0:E) 1
  have hx : ContinuousOn (uncurry x) (Icc 0 S ×ˢ U) :=
    (direction_continuous hy.2.2.1 hST p).sub (direction_continuous hy.2.2.1 hST q)
  have hv : ContinuousOn (uncurry v) (Icc 0 S ×ˢ U) :=
    (direction_continuous hy.2.2.2.1 hST p).sub (direction_continuous hy.2.2.2.1 hST q)
  have hinit (w) (hw : w ∈ U) : ‖x 0 w‖ ≤ δ/4 ∧ ‖v 0 w‖ ≤ a*δ/4 := by
    constructor
    · simp only [x,A,hy.1.1,fderiv_id,sub_self,norm_zero]
      positivity
    · have h := (DV Y 0 p - DV Y 0 q).le_opNorm w
      rw [mem_sphere_zero_iff_norm.mp hw,mul_one] at h
      exact h.trans h0
  have hd (s) (hs : s ∈ Ioo 0 S) (w) (_ : w ∈ U) :
      HasDerivAt (fun r => x r w) (v s w) s ∧ HasDerivAt (fun r => v r w) (f s w) s := by
    have hi : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans hST⟩
    have hn := Ico_mem_nhds hi.1 hi.2
    have hi' := Ioo_subset_Ico_self hi
    have hp := label_time_derivative hy.2.2.1 hi
      (fun z => ((hy.2.1 s hi').2.2 z).hasDerivAt hn)
    have hq := label_time_derivative hy.2.2.2.1 hi
      (fun z => (hy.2.2.2.2 s hi' z).2.hasDerivAt hn)
    exact ⟨(hp p w).sub (hp q w), (hq p w).sub (hq q w)⟩
  have hpos (r) : 0 ≤ major δ a r := by unfold major; positivity
  have hforce (s) (hs : s ∈ Ioo 0 S) (h : ∀ w ∈ U, ‖x s w‖ ≤ major δ a s) :
      ∀ w ∈ U, ‖f s w‖ ≤ a^2 * major δ a s := by
    intro w hw
    have hw' := (fderiv ℝ (F K (Y.x s)) p - fderiv ℝ (F K (Y.x s)) q).le_opNorm w
    rw [mem_sphere_zero_iff_norm.mp hw,mul_one] at hw'
    exact hw'.trans (hf s hs (sphere_bound (hpos s) h))
  have hm := barrier hδ ha (isCompact_sphere (0:E) 1) hx (fun i hi => hv.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hi⟩)) hinit hd hforce t ht
  exact ⟨sphere_bound (hpos t) (fun w hw => (hm w hw).1),
    sphere_bound (mul_nonneg ha.le (hpos t)) (fun w hw => (hm w hw).2)⟩

end ColdSheet.Three.Early
