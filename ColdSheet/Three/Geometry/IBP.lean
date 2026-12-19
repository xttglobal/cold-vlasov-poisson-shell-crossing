/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Envelope
import ColdSheet.Three.Before.Periodic

/-! # Hölder integration by parts at a variable scale -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Geometry

variable {P g h : Potential} {a B ε M : ℝ} {e : E}

lemma integral_shift_derivative (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hg : Periodic3 g) (hgc : Continuous g) (e : E) :
    HasDerivAt (fun t : ℝ => ∫ x, g (x + -t • e) * P x ∂dq)
      (∫ x, g x * fderiv ℝ P x e ∂dq) 0 := by
  let H (t : ℝ) (x : E) := g x * P (x + t • e)
  let D (t : ℝ) (x : E) := g x * fderiv ℝ P (x + t • e) e
  have hh (t) : Continuous (H t) := hgc.mul
    (hP.continuous.comp (continuous_id.add continuous_const))
  have hD := hP.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := hp.derivative.bounded hD
  obtain ⟨R,hR⟩ := hg.bounded hgc
  have hder (x) (t : ℝ) : HasDerivAt (fun s => H s x) (D t x) t := by
    have he : HasDerivAt (fun u : ℝ => x + u • e) e t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const e).const_add x
    exact (((hP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t he).const_mul (g x))
  have hbound (x) (t) : ‖D t x‖ ≤ R * (C*‖e‖) := by
    unfold D
    rw [norm_mul]
    exact mul_le_mul (hR x) ((fderiv ℝ P _).le_of_opNorm_le (hC _) e) (norm_nonneg _)
      ((norm_nonneg _).trans (hR x))
  have hd : Continuous (D 0) := hgc.mul
    ((hD.comp (continuous_id.add continuous_const)).clm_apply continuous_const)
  have Hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := D) (μ := dq) (x₀ := (0 : ℝ)) (bound := fun _ => R * (C*‖e‖))
    univ_mem (Eventually.of_forall fun t => (hh t).aestronglyMeasurable)
    (integrable_dq_cont (hh 0)) hd.aestronglyMeasurable
    (Eventually.of_forall fun x t _ => hbound x t) (integrable_const _)
    (Eventually.of_forall fun x t _ => hder x t)
  have heq (t : ℝ) : (∫ x, g (x + -t • e) * P x ∂dq) = ∫ x, H t x ∂dq := by
    have hp' : Periodic3 (H t) := fun x y h => congrArg₂ (· * ·)
      (hg x y h) (hp.shift (t • e) x y h)
    rw [← integral_add_dq hp' (hh t) (-t • e)]
    simp only [H,neg_smul,add_assoc,neg_add_cancel,add_zero]
  simp_rw [heq]
  simpa only [D,zero_smul,add_zero] using Hder.2

lemma integral_shift_bound (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hg : Periodic3 g) (hgc : Continuous g) {F : Potential}
    (hf : Continuous F) (hf0 : ∀ x, 0 ≤ F x)
    (hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, |g (x + -t • e) - g x| ≤ F x * |t|) :
    |∫ x, g x * fderiv ℝ P x e ∂dq| ≤ ∫ x, F x * |P x| ∂dq := by
  rw [← Real.norm_eq_abs]
  refine (integral_shift_derivative hp hP hg hgc e).le_of_lip'
    (integral_nonneg (fun x => mul_nonneg (hf0 x) (abs_nonneg _))) ?_
  filter_upwards [hsmall] with t ht
  have hi : Continuous fun x : E => g (x + -t • e) * P x :=
    (hgc.comp (continuous_id.add continuous_const)).mul hP.continuous
  have hj : Continuous (fun x => g x * P x) := hgc.mul hP.continuous
  simp only [neg_zero,zero_smul,add_zero,sub_zero,Real.norm_eq_abs]
  rw [← integral_sub (integrable_dq_cont hi) (integrable_dq_cont hj), ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (integrable_dq_cont (hi.sub hj).abs)
      (integrable_dq_cont ((hf.mul hP.continuous.abs).mul continuous_const)) ?_)
  intro x
  dsimp only
  rw [← sub_mul,abs_mul,mul_right_comm (F x)]
  exact mul_le_mul_of_nonneg_right (ht x) (abs_nonneg _)

/-- No derivatives of either g or h are required. -/
theorem variable_ibp (hp : Periodic3 P) (hP : ContDiff ℝ 1 P)
    (hg : HolderBound g a B) (hgc : Continuous g)
    (hB : 0 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hc : Continuous h) (hper : Periodic3 h)
    (hM : 0 ≤ M) (hl : ∀ x y, |h x-h y| ≤ M * ‖x-y‖) (he : ‖e‖ = 1) :
    |∫ x, g x * fderiv ℝ P x e ∂dq| ≤
      (∫ x, B * h x ^ a * |fderiv ℝ P x e| ∂dq) +
      ∫ x, 2 * B * (1+M) * h x ^ (a-1) * |P x| ∂dq := by
  let G := cone g h B a
  let F := fun x => 2 * B * (1+M) * h x ^ (a-1)
  have hh' (x) := hε.trans_le (hh x)
  have hF : Continuous F := continuous_const.mul
    (hc.rpow_const (fun x => Or.inl (hh' x).ne'))
  have hF0 (x) : 0 ≤ F x := mul_nonneg (by positivity)
    (Real.rpow_nonneg (hh' x).le _)
  have hG : Continuous G := cone_continuous hB ha ha1 hg hε hh hM hl
  have hstep : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, |G (x + -t • e) - G x| ≤ F x * |t| := by
    have hlim : Tendsto (fun t : ℝ => M * |t|) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_const (y := M)).mul (continuous_id (X := ℝ)).abs).tendsto 0
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε))] with t ht x
    have hh₁ : ‖x + -t • e - x‖ = |t| := by
      rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_neg]
    have hstep := cone_small_step hB ha ha1 hg hε hh hM hl (x := x + -t • e) (y := x)
      (by rw [hh₁]; exact ht.le)
    rwa [hh₁] at hstep
  let D (x : E) := fderiv ℝ P x e
  have hD : Continuous D := (hP.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have herror : Continuous (fun x => B * h x ^ a * |D x|) :=
    (continuous_const.mul (hc.rpow_const (fun x => Or.inl (hh' x).ne'))).mul hD.abs
  have hi : Integrable (fun x => (g x-G x) * D x) dq := integrable_dq_cont ((hgc.sub hG).mul hD)
  have hj : Integrable (fun x => G x * D x) dq := integrable_dq_cont (hG.mul hD)
  have heq : (fun x => g x * D x) =
      (fun x => (g x-G x) * D x) + (fun x => G x * D x) := by
    ext x
    simp only [Pi.add_apply,sub_mul,sub_add_cancel]
  change |∫ x, g x * D x ∂dq| ≤ _
  rw [heq]
  change |∫ x, (g x-G x)*D x + G x*D x ∂dq| ≤ _
  rw [integral_add hi hj]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (integral_shift_bound hp hP (cone_periodic g B a hper) hG hF hF0 hstep))
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs (integrable_dq_cont herror) ?_)
  intro x
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (cone_error hB ha hg hh' _) (abs_nonneg _)

end ColdSheet.Three.Geometry
