/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Kernel
import ColdSheet.Three.Sheet.Dyadic
import ColdSheet.Three.Density.Translate

/-! # A logarithmic bound on translations of the Green force

Cap the scalar majorant by the actual jump. This supplies integrability
without constructing an integrable singular majorant separately. -/
noncomputable section
open Set Filter MeasureTheory ColdSheet.Three.Geometry
namespace ColdSheet.Three.Density

variable {Γ : Potential} {K : Field} {D C : ℝ}

def kernelCap (C D : ℝ) (z : E) := C * min D (td 0 z) / td 0 z ^ 3

lemma kernelCap_nonneg (hC : 0 ≤ C) (hD : 0 ≤ D) (z : E) : 0 ≤ kernelCap C D z :=
  div_nonneg (mul_nonneg hC (le_min hD (td_nonneg _ _))) (pow_nonneg (td_nonneg _ _) _)

lemma kernelCap_measurable (C D : ℝ) : Measurable (kernelCap C D) := by
  have hm : Measurable (td 0) := (continuous_td.comp (continuous_const.prodMk continuous_id)).measurable
  exact (measurable_const.mul (measurable_const.min hm)).div (hm.pow_const _)

lemma near_cap (hg : IsGreen Γ K) (hD : 0 ≤ D) (hC : 0 < C)
    (hk : ∀ z, proj z ≠ 0 → ‖K z‖ ≤ C / td z 0 ^ 2)
    {A : ℝ} (hA : 3*C ≤ A) (z : E) (hz : td 0 z ≤ 3*D) :
    ‖K z‖ ≤ kernelCap A D z := by
  by_cases he : proj z = 0
  · have h0 : K 0 = 0 := Kernel.self_neg (by simpa using Kernel.odd_kernel hg 0)
    rw [hg.2.1 z 0 (he.trans proj_zero.symm),h0,norm_zero]
    exact kernelCap_nonneg ((by positivity : 0 ≤ 3*C).trans hA) hD _
  have hd : 0 < td 0 z := lt_of_le_of_ne (td_nonneg _ _) (fun h =>
    he (((td_zero_iff 0 z).mp h.symm).symm.trans proj_zero))
  refine (hk z he).trans ?_
  rw [td_comm z 0,kernelCap]
  have hl : td 0 z ≤ 3 * min D (td 0 z) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    exact le_min hz (by linarith)
  have hm := mul_le_mul_of_nonneg_left hl hC.le
  rw [← mul_assoc,mul_comm C 3] at hm
  refine (le_div_iff₀ (pow_pos hd 3)).mpr ?_
  exact (show C / td 0 z ^ 2 * td 0 z ^ 3 = C * td 0 z by field_simp).le.trans
    (hm.trans (mul_le_mul_of_nonneg_right hA (le_min hD hd.le)))

theorem kernelCap_bound (hg : IsGreen Γ K) :
    ∃ A : ℝ, 0 < A ∧ ∀ h z : E,
      ‖K (z+h) - K z‖ ≤ kernelCap A ‖h‖ z + kernelCap A ‖h‖ (z+h) := by
  obtain ⟨C,hC,hc⟩ := hg.2.2.2.2.2.2.2.2.2.2 0
  obtain ⟨L,hL,hl⟩ := hg.2.2.2.2.2.2.2.2.2.2 1
  have hk (z) (hz : proj z ≠ 0) : ‖K z‖ ≤ C / td z 0 ^ 2 := by
    simpa only [norm_iteratedFDeriv_zero,Nat.add_zero] using hc z hz
  have hd (z) (hz : proj z ≠ 0) : ‖fderiv ℝ K z‖ ≤ L / td z 0 ^ 3 := by
    simpa only [norm_iteratedFDeriv_one] using hl z hz
  let A := max (3*C) (8*L)
  have ha : 0 < A := (by positivity : 0 < 3*C).trans_le (le_max_left _ _)
  refine ⟨A,ha,?_⟩
  intro h z
  rcases le_or_gt (td 0 z) (2 * ‖h‖) with hn|hf
  · have hn' : td 0 (z+h) ≤ 3 * ‖h‖ := by
      have h₁ := td_le_norm_sub (z+h) z
      rw [add_sub_cancel_left,td_comm] at h₁
      linarith only [td_triangle 0 z (z+h),h₁,hn]
    rw [norm_sub_rev]
    exact (norm_sub_le _ _).trans (add_le_add
      (near_cap hg (norm_nonneg _) hC hk (le_max_left _ _) z (by linarith [norm_nonneg h]))
      (near_cap hg (norm_nonneg _) hC hk (le_max_left _ _) _ hn'))
  · have hp : 0 < td 0 z := (mul_nonneg zero_le_two (norm_nonneg _)).trans_lt hf
    have h₀ := Stability.far_kernel hg hL hd hp (td_comm 0 z).le
      (y := z+h) (by rw [add_sub_cancel_left]; linarith only [hf])
    rw [add_sub_cancel_left] at h₀
    refine h₀.trans (le_add_of_le_of_nonneg ?_ (kernelCap_nonneg ha.le (norm_nonneg _) _))
    rw [kernelCap,min_eq_left (by linarith [norm_nonneg h] : ‖h‖ ≤ td 0 z)]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 8*L ≤ A from le_max_right _ _) (norm_nonneg _))
        (pow_pos hp 3).le)
    exact le_of_eq (by field_simp; ring)

lemma clipped_jump (hg : IsGreen Γ K) (hC : 0 < C) (h : E) (n : ℕ) :
    let f := fun z => min ‖K (z+h) - K z‖ (kernelCap C ‖h‖ z)
    Integrable f dq ∧ Measurable f ∧ Periodic3 f ∧
      (∫ z, f z ∂dq) ≤ 128*C * (scale n + n*‖h‖) := by
  intro f
  have hi := hg.2.2.2.1
  have hm : Measurable f :=
    ((hg.measurable.comp (measurable_id.add measurable_const)).sub hg.measurable).norm.min
      (kernelCap_measurable C ‖h‖)
  have hfi : Integrable f dq := by
    refine ((integrable_translate_dq hg.2.1 hi h).sub hi).norm.mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (kernelCap_nonneg hC.le (norm_nonneg _) z))]
      exact min_le_left _ _
  have hp : Periodic3 f := by
    intro x y he
    simp only [f,kernelCap,td,he,hg.2.1 x y he,hg.2.1 (x+h) (y+h) (by rw [proj_add,proj_add,he])]
  refine ⟨hfi,hm,hp,Sheet.dyadic_force (q := 0) hC.le (norm_nonneg _) hfi ?_
    (fun _ _ => min_le_right _ _) n⟩
  intro z hz
  simp only [f,kernelCap,hz,zero_pow (by decide : 3 ≠ 0),div_zero,min_eq_right (norm_nonneg _)]

theorem kernel_translation (hg : IsGreen Γ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : E, ∀ n : ℕ,
      (∫ z, ‖K (z+h) - K z‖ ∂dq) ≤ C * (scale n + n*‖h‖) := by
  obtain ⟨A,hA,hcap⟩ := kernelCap_bound hg
  refine ⟨256*A,by positivity,?_⟩
  intro h n
  let f := fun v z => min ‖K (z+v) - K z‖ (kernelCap A ‖v‖ z)
  obtain ⟨hi,_,_,hb⟩ := clipped_jump hg hA h n
  obtain ⟨hi',hm',hp',hb'⟩ := clipped_jump hg hA (-h) n
  have hle (z) : ‖K (z+h) - K z‖ ≤ f h z + f (-h) (z+h) := by
    simp only [f,add_neg_cancel_right,norm_neg,norm_sub_rev (K z) (K (z+h))]
    have hn (x : E) := kernelCap_nonneg hA.le (norm_nonneg h) x
    rcases le_total ‖K (z+h) - K z‖ (kernelCap A ‖h‖ z) with hx|hx
    · rw [min_eq_left hx]
      exact le_add_of_nonneg_right (le_min (norm_nonneg _) (hn _))
    rw [min_eq_right hx]
    rcases le_total ‖K (z+h) - K z‖ (kernelCap A ‖h‖ (z+h)) with hy|hy
    · rw [min_eq_left hy]; exact le_add_of_nonneg_left (hn _)
    rw [min_eq_right hy]
    exact hcap h z
  have hi₁ := integrable_translate_dq hp' hi' h
  have hi₂ := ((integrable_translate_dq hg.2.1 hg.2.2.2.1 h).sub hg.2.2.2.1).norm
  refine (integral_mono hi₂ (hi.add hi₁) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hi₁,integral_add_dq_measurable hp' hm' h]
  have hb'' := hb'.trans_eq (congrArg (fun a => 128*A*(scale n+n*a)) (norm_neg h))
  exact (add_le_add hb hb'').trans_eq (by ring)

end ColdSheet.Three.Density
