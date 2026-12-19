/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Bootstrap
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Compare matrix-valued curves, using only directional derivatives on
the open time interval. The acceleration bound may use the entire past. -/
noncomputable section
open Set Real
namespace ColdSheet.Three.Density.Track

variable {T : ℝ} {x v f : ℝ → E → Mat} {u z : ℝ → ℝ}

lemma matrix_fence {X : ℝ → Mat} (ht : 0 ≤ T)
    (hc : ContinuousOn X (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (h0 : X 0 = 0)
    (hd : ∀ s ∈ Ioo 0 T, ∃ F : Mat, ∃ w : ℝ,
      (∀ y, HasDerivAt (fun r => X r y) (F y) s) ∧ HasDerivAt u w s ∧ ‖F‖ ≤ w) :
    ‖X T‖ ≤ u T-u 0 := by
  have h (y : E) (hy : ‖y‖ = 1) : ‖X T y‖ ≤ u T-u 0 := by
    obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (X T y)
    change g (X T y) = ‖X T y‖ at he
    let b (s) := u s - g (X s y)
    have hb (s) (hs : s ∈ interior (Icc 0 T)) : DifferentiableAt ℝ b s ∧ 0 ≤ deriv b s := by
      rw [interior_Icc] at hs
      obtain ⟨F,w,hF,hw,hfw⟩ := hd s hs
      have hdb : HasDerivAt b (w-g (F y)) s := hw.sub (g.hasFDerivAt.comp_hasDerivAt s (hF y))
      refine ⟨hdb.differentiableAt,hdb.deriv.symm ▸ sub_nonneg.mpr ?_⟩
      exact (le_abs_self _).trans ((g.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
          ((F.le_opNorm y).trans (by simpa only [hy,mul_one] using hfw))))
    have hm : MonotoneOn b (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hu.sub (g.continuous.comp_continuousOn (hc.clm_apply continuousOn_const)))
      (fun s hs => (hb s hs).1.differentiableWithinAt) (fun s hs => (hb s hs).2)
    have hi := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simp only [b,he,h0,zero_apply,map_zero,sub_zero] at hi
    linarith
  exact ContinuousLinearMap.opNorm_le_of_unit_norm
    ((norm_nonneg _).trans (h (axes 0) (axes.norm_eq_one _))) h

theorem enclose (hT : 0 ≤ T)
    (hx : ContinuousOn (Function.uncurry x) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hp : ∀ s ∈ Icc 0 T, Periodic3 (x s))
    (h0 : ∀ p, x 0 p = 0 ∧ v 0 p = 0)
    (hd : ∀ s ∈ Ioo 0 T, ∀ p y, HasDerivAt (fun r => x r p y) (v s p y) s ∧
      HasDerivAt (fun r => v r p y) (f s p y) s)
    (hu : ContinuousOn u (Icc 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hup : 0 < u 0) (hzp : 0 ≤ z 0) (hdu : ∀ s ∈ Ioo 0 T, HasDerivAt u (z s) s)
    (hf : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ p, ‖x s p‖ ≤ u s) →
      ∀ s ∈ Ioo 0 t, ∀ p, ∃ w, HasDerivAt z w s ∧ ‖f s p‖ ≤ w) :
    ∀ p, ‖x T p‖ ≤ u T ∧ ‖v T p‖ ≤ z T := by
  have hrep (s : ℝ) (hs : s ∈ Icc 0 T) (p : E) := hp s hs p (rep (proj p)) (proj_rep _).symm
  have vel (t) (ht : t ∈ Icc 0 T) (hb : ∀ s ∈ Icc 0 t, ∀ p, ‖x s p‖ ≤ u s)
      (p) : ‖v t p‖ ≤ z t := by
    have hc : ContinuousOn (fun r => v r p) (Icc 0 t) :=
      hv.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h =>
        ⟨⟨h.1,h.2.trans ht.2⟩,mem_univ _⟩)
    refine (matrix_fence ht.1 hc (hz.mono (Icc_subset_Icc_right ht.2)) (h0 p).2 ?_).trans
      (sub_le_self _ hzp)
    intro r hr
    obtain ⟨w,hw,hf'⟩ := hf t ht hb r hr p
    exact ⟨f r p,w,fun y => (hd r ⟨hr.1,hr.2.trans_le ht.2⟩ p y).2,hw,hf'⟩
  let b := fun s p => ‖x s p‖ - u s
  have hc : ContinuousOn (Function.uncurry b) (Icc 0 T ×ˢ cube) :=
    (hx.mono (prod_mono_right (subset_univ _))).norm.sub
      (hu.comp continuousOn_fst (fun _ h => h.1))
  have h₀ : ∀ p ∈ cube, b 0 p < 0 := by
    intro p _
    simp only [b,(h0 p).1,norm_zero,sub_neg,hup]
  have hs (t) (ht : t ∈ Icc 0 T) (hb : ∀ r ∈ Icc 0 t, ∀ p ∈ cube, b r p ≤ 0) :
      ∀ p ∈ cube, b t p < 0 := by
    intro p _
    have hb' (r) (hr : r ∈ Icc 0 t) (q) : ‖x r q‖ ≤ u r := by
      rw [hrep r ⟨hr.1,hr.2.trans ht.2⟩]
      exact sub_nonpos.mp (hb r hr _ (rep_mem _))
    have hc' : ContinuousOn (fun r => x r p) (Icc 0 t) :=
      hx.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h =>
        ⟨⟨h.1,h.2.trans ht.2⟩,mem_univ _⟩)
    refine sub_neg.mpr ((matrix_fence ht.1 hc' (hu.mono (Icc_subset_Icc_right ht.2))
      (h0 p).1 ?_).trans_lt (sub_lt_self _ hup))
    intro r hr
    have hr' : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le ht.2⟩
    exact ⟨v r p,z r,fun y => (hd r hr' p y).1,hdu r hr',
      vel r (Ioo_subset_Icc_self hr') (fun s h => hb' s ⟨h.1,h.2.trans hr.2.le⟩) p⟩
  have hall (t) (ht : t ∈ Icc 0 T) (p) : ‖x t p‖ ≤ u t := by
    rw [hrep t ht p]
    exact (sub_neg.mp (uniform_bootstrap hc h₀ hs t ht _ (rep_mem _))).le
  exact fun p => ⟨hall T (right_mem_Icc.mpr hT) p, vel T (right_mem_Icc.mpr hT) hall p⟩

end ColdSheet.Three.Density.Track
