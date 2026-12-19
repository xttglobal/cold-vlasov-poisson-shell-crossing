/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Source

/-! # The softened label derivative on a nonsingular interval

In the difference between two label derivatives only the coefficient of
the change in the deformation needs a logarithmic estimate. For the change
in the observation point a polynomial bound is sufficient. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace ColdSheet.Three.Early
open Geometry

variable {Γ χ : Potential} {K Y : Field} {ε C k M : ℝ}

private lemma gradient_row (hk : k ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    (hb : ScaleBounds (fderiv ℝ K) ε C)
    (hl : ∀ p q, k * td p q ≤ td (Y p) (Y q)) (q p : E) :
    ‖fderiv ℝ K (Y q - Y p)‖ ≤ C/k^3 * row ε q p := by
  have hd := add_pos_of_pos_of_nonneg he (td_nonneg q p)
  have hp := hk.1
  have hr : k*(ε + td q p) ≤ ε + td (Y q - Y p) 0 := by
    rw [mul_add,Limit.td_sub]
    exact add_le_add (mul_le_of_le_one_left he.le hk.2) (hl _ _)
  refine (hb _ _ (mul_pos hp hd) hr).1.trans_eq ?_
  rw [mul_pow,row]
  field_simp

private lemma label_gradient_pair (hk : k ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1)
    (hC : 0 < C) (hd : Differentiable ℝ (fderiv ℝ K))
    (hb : ScaleBounds (fderiv ℝ K) ε C)
    (hy : Differentiable ℝ Y) (hm : ∀ p, ‖fderiv ℝ Y p‖ ≤ M)
    (hl : ∀ p q, k * td p q ≤ td (Y p) (Y q)) (q p z : E) :
    ‖derivPair K Y q z - derivPair K Y p z‖ ≤
      (C/k^3 * ‖fderiv ℝ Y q - fderiv ℝ Y p‖) * row ε q z +
      C * M^2 / ε^4 * ‖q-p‖ := by
  have hY : ‖Y q - Y p‖ ≤ M * ‖q-p‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hy x) (fun x _ => hm x) (mem_univ p) (mem_univ q)
  have hx := (soft_global hd hb hC he).2 (Y q - Y z) (Y p - Y z)
  rw [sub_sub_sub_cancel_right] at hx
  have hy' := hx.trans (mul_le_mul_of_nonneg_left hY (by positivity))
  refine (compose_change (gradient_row hk he.1 hb hl q z) hy' (hm p) le_rfl).trans_eq ?_
  ring

private lemma integrated_gradient (hk : k ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1)
    (hC : 0 < C) (hd : Differentiable ℝ (fderiv ℝ K))
    (hb : ScaleBounds (fderiv ℝ K) ε C)
    (hy : Differentiable ℝ Y) (hm : ∀ p, ‖fderiv ℝ Y p‖ ≤ M)
    (hl : ∀ p q, k * td p q ≤ td (Y p) (Y q)) (q p : E) :
    ‖(∫ z, derivPair K Y q z ∂dq) - ∫ z, derivPair K Y p z ∂dq‖ ≤
      C/k^3 * (64 * (2 + (Real.log 2)⁻¹)) * (1 - Real.log ε) *
        ‖fderiv ℝ Y q - fderiv ℝ Y p‖ + C * M^2 / ε^4 * ‖q-p‖ := by
  let A := C/k^3 * ‖fderiv ℝ Y q - fderiv ℝ Y p‖
  let B := C * M^2 / ε^4 * ‖q-p‖
  have ha := (row_integrable he.1 q).const_mul A
  have hbi : Integrable (fun _ : E => B) dq := integrable_const _
  rw [← integral_sub (derivPair_integrable hd hy.continuous q)
    (derivPair_integrable hd hy.continuous p)]
  refine (norm_integral_le_of_norm_le (ha.add hbi) (Eventually.of_forall
    (label_gradient_pair hk he hC hd hb hy hm hl q p))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ha hbi,integral_const_mul,integral_const,probReal_univ,one_smul]
  have hk' := hk.1
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left (row_log he q) (show 0 ≤ A by unfold A; positivity)).trans_eq ?_
  unfold A
  ring

theorem label_gradient (hg : IsGreen Γ K) (hχ : Mollifier χ) (hk : k ∈ Ioc (0:ℝ) 1)
    (hM : 0 < M) :
    ∃ L B : ℝ, 0 < L ∧ 0 < B ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ Y : Field,
      ContDiff ℝ 1 Y → (∀ p, ‖fderiv ℝ Y p‖ ≤ M) →
      (∀ p q, k * td p q ≤ td (Y p) (Y q)) → ∀ q p,
      ‖fderiv ℝ (F (softened K χ ε) Y) q - fderiv ℝ (F (softened K χ ε) Y) p‖ ≤
        L * (1 - Real.log ε) * ‖fderiv ℝ Y q - fderiv ℝ Y p‖ + B / ε^4 * ‖q-p‖ := by
  have hs := softBounds hg hχ
  obtain ⟨C,hC,hb⟩ := scale_bounds hg.2.1 hs
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hk' := hk.1
  refine ⟨C/k^3 * (64 * (2 + (Real.log 2)⁻¹)),C * M^2,by positivity,by positivity,?_⟩
  intro ε he Y hy hm hl q p
  obtain ⟨hd,_,hb'⟩ := hb ε he
  have h := force_derivative ((hs.1 ε he.1).differentiable (by simp)) hd hb' he.1 hy
  rw [h,h]
  exact integrated_gradient hk he hC hd hb' (hy.differentiable one_ne_zero) hm hl q p

end ColdSheet.Three.Early
