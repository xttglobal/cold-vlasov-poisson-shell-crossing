/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Approach
import ColdSheet.Three.Geometry.Det

/-! # Time increments of the deformation gradient

First take a time increment at two labels. Then differentiate the resulting
Lipschitz bound in the labels. This also works across the crossing, where
the velocity has no classical second derivatives.
-/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Geometry

variable {X : Sheet} {I : Set ℝ} {W : Field} {s t δ : ℝ}

theorem gradient_step (hI : Convex ℝ I) (hs : s ∈ I) (ht : t ∈ I)
    (hx : ∀ r ∈ I, ∀ q, HasDerivWithinAt (fun u => X.x u q) (X.v r q) I r)
    (hds : Differentiable ℝ (X.x s)) (hdt : Differentiable ℝ (X.x t))
    (hW : Differentiable ℝ W) (hd : 0 ≤ δ)
    (hv : ∀ r ∈ I, ∀ p q, ‖(X.v r - W) p - (X.v r - W) q‖ ≤ δ * ‖p-q‖) (q : E) :
    ‖A X t q - A X s q - (t-s) • fderiv ℝ W q‖ ≤ δ * ‖t-s‖ := by
  have hf : HasFDerivAt (fun p => X.x t p - X.x s p - (t-s) • W p)
      (A X t q - A X s q - (t-s) • fderiv ℝ W q) q :=
    ((hdt q).hasFDerivAt.sub (hds q).hasFDerivAt).sub ((hW q).hasFDerivAt.const_smul (t-s))
  apply hf.le_of_lip' (mul_nonneg hd (norm_nonneg _))
  refine Eventually.of_forall fun p => ?_
  let f (r : ℝ) := X.x r p - X.x r q - r • (W p - W q)
  let f' (r : ℝ) := X.v r p - X.v r q - (W p - W q)
  have hder (r) (hr : r ∈ I) : HasDerivWithinAt f (f' r) I r := by
    have hlin := ((hasDerivAt_id' r).smul_const (W p - W q)).hasDerivWithinAt (s := I)
    rw [one_smul] at hlin
    exact ((hx r hr p).sub (hx r hr q)).sub hlin
  have hbound (r) (hr : r ∈ I) : ‖f' r‖ ≤ δ * ‖p-q‖ := by
    have heq : f' r = (X.v r - W) p - (X.v r - W) q := by
      simp only [f', Pi.sub_apply]
      abel
    rw [heq]
    exact hv r hr p q
  have hb := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hs ht
  have he : f t - f s = (X.x t p - X.x s p - (t-s) • W p) -
      (X.x t q - X.x s q - (t-s) • W q) := by
    simp only [f, sub_smul, smul_sub]
    abel
  rw [he, mul_right_comm] at hb
  exact hb

variable {K : Field} {φ : Potential} {τ : ℝ}

lemma endpoint_slope (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (q : E) : HasDerivWithinAt (fun t => A X t q) (DV X τ q) (Iio τ) τ := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (s := Iio τ) (x := τ) (lt_irrefl τ)).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd := half_pos hε
  have he := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.1 _ hd
  obtain ⟨a,ha,he'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp he
  filter_upwards [Ioo_mem_nhdsLT hτ, Ioo_mem_nhdsLT ha] with t ht hta
  have hdiff (r) (hr : r ∈ Icc t τ) (hr' : r ≠ τ) : r ∈ Ico 0 τ :=
    ⟨ht.1.le.trans hr.1, hr.2.lt_of_ne hr'⟩
  have htime (r) (hr : r ∈ Icc t τ) (p : E) :
      HasDerivWithinAt (fun u => X.x u p) (X.v r p) (Icc t τ) r := by
    by_cases heq : r = τ
    · subst r
      exact (endpoint_velocity hτ hc hi p).Iic_of_Iio.mono Icc_subset_Iic_self
    · have hr' := hdiff r hr heq
      exact ((hc.1.2.1 r hr').2.2 p).hasDerivAt
        (Ico_mem_nhds (ht.1.trans_le hr.1) hr'.2) |>.hasDerivWithinAt
  have hv (r) (hr : r ∈ Icc t τ) (p q : E) :
      ‖(X.v r - X.v τ) p - (X.v r - X.v τ) q‖ ≤ ε / 2 * ‖p-q‖ := by
    by_cases heq : r = τ
    · subst r
      simpa only [sub_self, Pi.zero_apply, norm_zero] using mul_nonneg hd.le (norm_nonneg (p-q))
    have hr' := hdiff r hr heq
    have hsm : ContDiff ℝ ∞ (X.v r) := hc.1.2.2.2.1.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun x => ⟨hr', mem_univ x⟩)
    have hder (x) : HasFDerivAt (X.v r - X.v τ) (DV X r x - DV X τ x) x :=
      ((hsm.differentiable (by simp) x).hasFDerivAt).sub (hi.2.2.2.1 x).hasFDerivAt
    have hb := (he' (show r ∈ Ico a τ from ⟨hta.1.le.trans hr.1,hr'.2⟩)).1
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hder x).hasFDerivWithinAt) (fun x _ => hb x) (mem_univ q) (mem_univ p)
  have hb := gradient_step (X := X) (convex_Icc t τ) (right_mem_Icc.mpr ht.2.le)
    (left_mem_Icc.mpr ht.2.le) htime hi.2.2.1
    ((smooth_slice hc (Ioo_subset_Ico_self ht)).differentiable one_ne_zero) hi.2.2.2.1 hd.le hv q
  have hne := sub_ne_zero.mpr ht.2.ne
  rw [dist_eq_norm, slope_def_module]
  have heq : (t-τ)⁻¹ • (A X t q - A X τ q) - DV X τ q =
      (t-τ)⁻¹ • (A X t q - A X τ q - (t-τ) • DV X τ q) := by
    conv_rhs => rw [smul_sub, inv_smul_smul₀ hne]
  rw [heq, norm_smul, norm_inv]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg _)))
  rw [mul_comm (ε/2), inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)]
  exact half_lt_self hε

/-- The determinant falls transversely at every singular label. -/
theorem endpoint_fall (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q, J X τ q = 0 →
      fderiv ℝ jac (A X τ q) (DV X τ q) ≤ -c := by
  obtain ⟨c,hpos,hJ⟩ := hi.1
  refine ⟨c,hpos,fun q hq => ?_⟩
  have h := (jac_smooth.differentiable (by simp) (A X τ q)).hasFDerivAt.comp_hasDerivWithinAt_of_eq
    τ (endpoint_slope hτ hc hi q) rfl
  change HasDerivWithinAt (fun t => J X t q) (fderiv ℝ jac (A X τ q) (DV X τ q)) (Iio τ) τ at h
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio τ) (x := τ)
    (lt_irrefl τ)).mp h)
  filter_upwards [Ioo_mem_nhdsLT hτ] with t ht
  rw [slope_def_module, hq, sub_zero, smul_eq_mul, ← div_eq_inv_mul,
    div_le_iff_of_neg (sub_neg.mpr ht.2)]
  have hb := hJ t (Ioo_subset_Ico_self ht) q
  rwa [neg_mul, ← mul_neg, neg_sub]

end ColdSheet.Three.Geometry
