/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.BootstrapStart
import ColdSheet.Three.Geometry.Variation

/-! # Uniform linear approach of the classical position and deformation -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Early
open Geometry

variable {K : Field} {φ : Potential} {R : Sheet} {τ : ℝ}

private lemma final_velocity_control (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ))
    (hi : Inputs R τ) :
    ∃ M : ℝ, 0 < M ∧ (∀ q, ‖DV R τ q‖ ≤ M) ∧
      ∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc t τ, ∀ q,
        ‖R.v s q‖ ≤ M ∧ ∀ p, ‖R.v s p - R.v s q‖ ≤ M * ‖p-q‖ := by
  obtain ⟨D,hD,hb⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  let L := D + ‖DV R τ 0‖ + 1
  have hL : 0 < L := by unfold L; positivity
  let M := L + (1 + ‖R.v τ 0‖)
  have hM : L ≤ M := le_add_of_nonneg_right (by positivity)
  have he (q) : ‖DV R τ q‖ ≤ L-1 := by
    have h := (hb τ ⟨hτ.le,le_rfl⟩).2 q 0
    have h' := h.trans (mul_le_of_le_one_right hD.le
      (Real.rpow_le_one (td_nonneg _ _) (td_le_one _ _) (by norm_num)))
    exact (norm_le_norm_sub_add _ (DV R τ 0)).trans ((add_le_add h' le_rfl).trans_eq
      (by unfold L; ring))
  have hnear : ∀ᶠ t in 𝓝[<] τ,
      (∀ q, ‖DV R t q - DV R τ q‖ ≤ 1) ∧ ‖R.v t 0 - R.v τ 0‖ ≤ 1 := by
    filter_upwards [(hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.1 1 one_pos,
      (Metric.tendsto_nhds.mp (hi.2.1 0).2) 1 one_pos] with t hd hv
    rw [dist_eq_norm] at hv
    exact ⟨hd.1,hv.le⟩
  obtain ⟨a,ha,h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hnear
  refine ⟨M,hL.trans_le hM,fun q => (he q).trans ((sub_le_self _ zero_le_one).trans hM),?_⟩
  filter_upwards [Ioo_mem_nhdsLT hτ,Ioo_mem_nhdsLT ha] with t ht ht' s hs q
  have hd : Differentiable ℝ (R.v s) ∧ Periodic3 (R.v s) ∧
      (∀ p, ‖DV R s p - DV R τ p‖ ≤ 1) ∧ ‖R.v s 0 - R.v τ 0‖ ≤ 1 := by
    rcases hs.2.eq_or_lt with rfl|hτ'
    · exact ⟨hi.2.2.2.1,(endpoint_periodic hτ hc hi).2,by simp⟩
    have hpre : s ∈ Ico 0 τ := ⟨ht.1.le.trans hs.1,hτ'⟩
    exact ⟨(slice_smooth hc.1.2.2.2.1 hpre).differentiable (by simp),
      (hc.1.2.1 s hpre).2.1,h (show s ∈ Ico a τ from ⟨ht'.1.le.trans hs.1,hτ'⟩)⟩
  have hnorm (p) : ‖DV R s p‖ ≤ L :=
    (norm_le_norm_sub_add _ (DV R τ p)).trans ((add_le_add (hd.2.2.1 p) (he p)).trans_eq (by ring))
  have hl (p q : E) : ‖R.v s p - R.v s q‖ ≤ L * ‖p-q‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd.1 x) (fun x _ => hnorm x) (mem_univ q) (mem_univ p)
  have hv := (periodic_lip hd.2.1 hl q 0).trans (mul_le_of_le_one_right hL.le (td_le_one _ _))
  exact ⟨(norm_le_norm_sub_add _ (R.v s 0)).trans (add_le_add hv
      ((norm_le_norm_sub_add _ (R.v τ 0)).trans (add_le_add hd.2.2.2 le_rfl))),
    fun p => (hl p q).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))⟩

theorem window_reference (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[<] τ, ∀ q,
      ‖R.v t q‖ ≤ M ∧ ‖DV R τ q‖ ≤ M ∧
      ‖R.x t q - R.x τ q‖ ≤ M * (τ-t) ∧ ‖A R t q - A R τ q‖ ≤ M * (τ-t) := by
  obtain ⟨M,hM,hDV,hv⟩ := final_velocity_control hτ hc hi
  refine ⟨M,hM,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hτ,hv] with t ht hvel q
  have htime (s) (hs : s ∈ Icc t τ) (p : E) :
      HasDerivWithinAt (fun u => R.x u p) (R.v s p) (Icc t τ) s := by
    rcases hs.2.eq_or_lt with rfl|h
    · exact (endpoint_velocity hτ hc hi p).Iic_of_Iio.mono Icc_subset_Iic_self
    have hpre : s ∈ Ico 0 τ := ⟨ht.1.le.trans hs.1,h⟩
    exact ((hc.1.2.1 s hpre).2.2 p).hasDerivAt (Ico_mem_nhds
      (ht.1.trans_le hs.1) h) |>.hasDerivWithinAt
  have hl := left_mem_Icc.mpr ht.2.le
  have hr := right_mem_Icc.mpr ht.2.le
  have hv' (s) (hs : s ∈ Icc t τ) (p q : E) :
      ‖(R.v s - (fun _ : E => (0:E))) p - (R.v s - (fun _ : E => (0:E))) q‖ ≤ M * ‖p-q‖ := by
    simpa only [Pi.sub_apply,sub_zero] using (hvel s hs q).2 p
  have ha := gradient_step (X := R) (W := fun _ => 0) (convex_Icc t τ) hr hl htime
    hi.2.2.1 ((smooth_slice hc (Ioo_subset_Ico_self ht)).differentiable one_ne_zero)
    (differentiable_const _) hM.le hv' q
  have hx := (convex_Icc t τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => htime s hs q) (fun s hs => (hvel s hs q).1) hr hl
  have heq : ‖t-τ‖ = τ-t := by rw [norm_sub_rev,Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
  rw [heq] at hx ha
  have hz : (t-τ) • fderiv ℝ (fun _ : E => (0:E)) q = (0:Mat) := by
    rw [fderiv_const_apply]
    ext v
    simp
  rw [hz,sub_zero] at ha
  exact ⟨(hvel t hl q).1,hDV q,hx,ha⟩

end ColdSheet.Three.Early
