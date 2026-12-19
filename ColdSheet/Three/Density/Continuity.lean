/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Norm
import ColdSheet.Three.Before.Time
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Time continuity of the displacement seminorm

Each scale is a continuous-function norm on a compact product. On an earlier
closed time interval the second spatial derivative gives a geometric majorant.
-/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {T a b : ℝ} {f : ℝ → Field}

lemma smooth_label_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℝ → E → G} (hf : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => fderiv ℝ (u z.1) z.2) (Ico 0 T ×ˢ univ) := by
  have hd := hf.fderivWithin ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ) (m := ∞) (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr ?_
  rintro ⟨t,q⟩ hz
  have h1 := (hf.differentiableOn (by simp) (t,q) hz).hasFDerivWithinAt
  exact (h1.comp_hasFDerivAt q (hasFDerivAt_prodMk_right t q)
    (Filter.Eventually.of_forall (fun _ => ⟨hz.1, mem_univ _⟩))).fderiv

lemma continuous_modulus (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ico 0 T, Periodic3 (f t)) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun t => modulus (f t) r) (Ico 0 T) := by
  letI : CompactSpace (Domain r) :=
    isCompact_iff_compactSpace.mp (isCompact_cube.prod (isCompact_closedBall _ _))
  let Z := ↥(Ico 0 T) × Domain r
  have hu (k : Z → E) (hk : Continuous k) : Continuous (fun z : Z => f z.1.val (k z)) :=
    hf.continuousOn.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk hk)
      (fun z => ⟨z.1.property, mem_univ _⟩)
  have hq : Continuous (fun z : Z => z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hv : Continuous (fun z : Z => z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  let d : C(Z,E) := ⟨fun z => secondDiff (f z.1.val) z.2.val.1 z.2.val.2, by
    unfold secondDiff
    exact ((hu _ (hq.add hv)).add (hu _ (hq.sub hv))).sub
      ((continuous_const (y := (2:ℝ))).smul (hu _ hq))⟩
  apply continuousOn_iff_continuous_restrict.mpr
  refine ((continuous_const (y := r⁻¹)).mul d.curry.continuous.norm).congr ?_
  intro t
  exact (modulus_eq_norm (hp t t.property) (slice_smooth hf t.property).continuous hr
    (f := d.curry t) (fun _ => rfl)).symm

theorem continuous_seminorm (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ico 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ico 0 T, Periodic3 (f t)) (ha : 0 ≤ a) (hb : b < T) :
    ContinuousOn (fun t => seminorm (f t)) (Icc a b) := by
  have hsub : Icc a b ⊆ Ico 0 T := fun t h => ⟨ha.trans h.1,h.2.trans_lt hb⟩
  let D := fun t => fderiv ℝ (f t)
  have hh := smooth_label_derivative (u := D) (smooth_label_derivative hf)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b) |>.prod isCompact_cube).exists_bound_of_continuousOn
    (hh.continuousOn.mono (prod_mono hsub (subset_univ cube)))
  let M := max B 0
  have hm : 0 ≤ M := le_max_right _ _
  have hs : Summable scale := by unfold scale; simpa only [one_div] using summable_geometric_two
  refine continuousOn_tsum (f := fun j t => modulus (f t) (scale j))
    (fun j => (continuous_modulus hf hp (scale_pos j)).mono hsub) (hs.mul_left M) ?_
  intro j t ht
  have hc := slice_smooth hf (hsub ht)
  have hD : ContDiff ℝ ∞ (D t) := hc.fderiv_right (by simp)
  have hM (x : E) : ‖fderiv ℝ (D t) x‖ ≤ M := by
    rw [(hp t (hsub ht)).derivative.derivative x (rep (proj x)) (proj_rep _).symm]
    exact (hB (t,rep (proj x)) ⟨ht,rep_mem _⟩).trans (le_max_left _ _)
  have hL (x y : E) : ‖D t y - D t x‖ ≤ M * ‖y-x‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hD.differentiable (by simp) z) (fun z _ => hM z) (mem_univ x) (mem_univ y)
  rw [Real.norm_of_nonneg (modulus_nonneg _ (scale_pos j).le)]
  refine modulus_le _ (scale_pos j) ?_
  intro q v hv
  exact ((second_le_lipschitz (hc.differentiable (by simp)) hL q v).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hm)).trans_eq (by ring)

theorem continuous_displacement {K : Field} {φ : Potential} {Y : Sheet}
    (h : SmoothSheet K φ Y (Ico 0 T)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    ContinuousOn (fun t => seminorm (Y.x t - Y.x a)) (Icc a b) := by
  have hx := h.2.2.1
  have ha' : a ∈ Ico 0 T := ⟨ha,hab.trans_lt hb⟩
  refine continuous_seminorm (f := fun t => Y.x t - Y.x a) ?_ ?_ ha hb
  · exact hx.sub (((slice_smooth hx ha').comp contDiff_snd).contDiffOn)
  · exact fun t ht => displacement_periodic (h.2.1 t ht).1 (h.2.1 a ha').1

end ColdSheet.Three.Density
