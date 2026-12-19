/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Open
import ColdSheet.Three.Geometry.Distance
import ColdSheet.Three.Before.Stability

/-! # Uniform convergence from the energy estimate on an earlier interval -/
noncomputable section
open Set Filter MeasureTheory Real ColdSheet.Three.Geometry
open scoped ContDiff
namespace ColdSheet.Three.Density

/-- A fixed positive bump gives a modulus independent of the point where
the sup norm is tested. No volume estimate for small balls is needed. -/
lemma uniform_of_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ g : Field, Periodic3 g → ContDiff ℝ ∞ g →
      seminorm g ≤ 1 → (∫ p, ‖g p‖^2 ∂dq) < d → ∀ q, ‖g q‖ < ε := by
  let b : Potential := fun p => (max 0 (ε - 3 * td p 0))^2
  have hb : Continuous b := (continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_td.comp
      (continuous_id.prodMk continuous_const))))).pow _
  have hp : Periodic3 b := by intro x y he; simp only [b,td,he]
  have hd : 0 < ∫ p, b p ∂dq := by
    have hn (p) : 0 ≤ b p := sq_nonneg _
    by_contra! he
    have hz := (integral_eq_zero_iff_of_nonneg hn (integrable_dq_cont hb)).mp
      (he.antisymm (integral_nonneg hn))
    have hzero : b 0 = 0 := congrFun (hp.zero_of_ae hb hz) 0
    simp only [b,(td_zero_iff 0 0).mpr rfl,mul_zero,sub_zero,max_eq_right hε.le] at hzero
    exact (sq_pos_of_pos hε).ne' hzero
  refine ⟨_,hd,?_⟩
  intro g hper hc hnorm hlow q
  obtain ⟨M,hM⟩ := hper.bounded hc.continuous
  have hsum := summable_smooth hc hper.derivative
  have hder (p) : ‖fderiv ℝ g p‖ ≤ 3 :=
    (derivative_le_seminorm hper hM hsum p).trans (mul_le_of_le_one_right (by norm_num) hnorm)
  have hl (p q : E) : ‖g p - g q‖ ≤ 3*‖p-q‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hc.differentiable (by simp) x) (fun x _ => hder x) (mem_univ q) (mem_univ p)
  by_contra! hq
  have hh (p : E) : b p ≤ ‖g (p+q)‖^2 := by
    apply pow_le_pow_left₀ (le_max_left _ _)
    apply max_le (norm_nonneg _)
    have h := periodic_lip (hper.shift q) (C := 3)
      (fun x y => by simpa only [add_sub_add_right_eq_sub] using hl (x+q) (y+q)) p 0
    rw [zero_add] at h
    have h' := norm_sub_norm_le (g q) (g (p+q))
    rw [norm_sub_rev] at h'
    linarith only [h,h',hq]
  have hf : Periodic3 (fun p => ‖g p‖^2) :=
    fun x y h => by simp only [hper x y h]
  rw [← integral_add_dq hf (hc.continuous.norm.pow 2) q] at hlow
  exact (not_le_of_gt hlow) (integral_mono (integrable_dq_cont hb)
    (integrable_dq_cont ((hc.continuous.comp (continuous_id.add continuous_const)).norm.pow 2)) hh)

lemma gradient_difference {φ ψ : Potential} (hφ : Datum φ) (hψ : Datum ψ) :
    u₀ (ψ-φ) = u₀ ψ - u₀ φ := by
  funext q
  unfold u₀ gradient
  rw [fderiv_sub (hψ.1.2.1.differentiable (by simp) q)
    (hφ.1.2.1.differentiable (by simp) q), map_sub]
  rfl

lemma initial_energy {φ ψ : Potential} {X Y : Sheet} {r : ℝ}
    (hφ : Datum φ) (hψ : Datum ψ) (hx : Initial φ X) (hy : Initial ψ Y)
    (hr : bNorm (ψ-φ) < r) :
    (∫ q, ‖X.x 0 q - Y.x 0 q‖^2 + ‖X.v 0 q - Y.v 0 q‖^2 ∂dq) ≤ r^2 := by
  rw [hx.1,hy.1,hx.2,hy.2]
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
  have hp : Periodic3 (ψ-φ) :=
    fun p q h => congrArg₂ (· - ·) (hψ.1.1 p q h) (hφ.1.1 p q h)
  have hc : ContDiff ℝ ∞ (ψ-φ) := hψ.1.2.1.sub hφ.1.2.1
  have hb (q : E) : ‖u₀ φ q - u₀ ψ q‖^2 ≤ r^2 := by
    rw [norm_sub_rev,← Pi.sub_apply,← gradient_difference hφ hψ]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_gradient_le hp hc q).trans hr.le) _
  have h : Continuous (fun q => ‖u₀ φ q - u₀ ψ q‖^2) :=
    ((gradient_smooth hφ.1.2.1).continuous.sub (gradient_smooth hψ.1.2.1).continuous).norm.pow 2
  simpa using integral_mono (integrable_dq_cont h) (integrable_const (r^2)) hb

theorem velocity_close {K : Field} {Γ φ : Potential} {X : Sheet} {τ a ε M : ℝ}
    (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 τ)) (hM : 0 ≤ M)
    (hX : ∀ t ∈ Icc 0 a, ∀ x, rho (X.x t) x ≤ M ∧
      ‖fderiv ℝ (convolution K (rho (X.x t))) x‖ ≤ M)
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ψ : Potential} {Y : Sheet} {T t : ℝ}, Datum ψ →
      bNorm (ψ-φ) < r → Classical K ψ Y (Ico 0 T) → t ∈ Ico 0 τ → t ∈ Ico 0 T → t ≤ a →
      (∀ s ∈ Icc 0 t, ∀ x, ‖fderiv ℝ (convolution K (rho (Y.x s))) x‖ ≤ M) →
      seminorm (Y.v t - X.v t) ≤ 1 → ∀ q, ‖(Y.v t - X.v t) q‖ < ε := by
  obtain ⟨d,hd,hδ⟩ := uniform_of_energy hε
  let C := 2 + 12*M^2
  have hC : 0 ≤ C := add_nonneg zero_le_two (mul_nonneg (by norm_num) (sq_nonneg _))
  obtain ⟨r,hr,hr'⟩ := exists_between (sqrt_pos.mpr (div_pos hd (exp_pos (C*a))))
  refine ⟨r,hr,?_⟩
  intro ψ Y T t hψ hn hy ht ht' hta hY hv
  have he := classicalStability hg hx hy ht ht' hM
    (fun s hs => hX s ⟨hs.1,hs.2.trans hta⟩) hY
  have h₀ := initial_energy hφ hψ hx.1.1 hy.1.1 hn
  have hc := (slice_smooth hy.1.2.2.2.1 ht').sub (slice_smooth hx.1.2.2.2.1 ht)
  refine hδ _ (periodic_sub (hy.1.2.1 t ht').2.1 (hx.1.2.1 t ht).2.1) hc hv ?_
  have hd' : exp (C*a) * r^2 < d := by
    rw [mul_comm]
    exact (lt_div_iff₀ (exp_pos _)).mp (sq_lt_sq.mpr (by
      rw [abs_of_pos hr,abs_of_nonneg (sqrt_nonneg _)]
      exact hr') |>.trans_eq (sq_sqrt (div_nonneg hd.le (exp_pos _).le)))
  have hx' := ((slice_smooth hx.1.2.2.1 ht).sub (slice_smooth hy.1.2.2.1 ht')).continuous
  have hv' := ((slice_smooth hx.1.2.2.2.1 ht).sub (slice_smooth hy.1.2.2.2.1 ht')).continuous
  have hle := integral_mono (integrable_dq_cont (hc.continuous.norm.pow 2))
    (integrable_dq_cont ((hx'.norm.pow 2).add (hv'.norm.pow 2)))
    (fun p => by simp only [Pi.pow_apply,Pi.add_apply]; rw [norm_sub_rev]; exact le_add_of_nonneg_left (sq_nonneg _))
  refine lt_of_le_of_lt (hle.trans he) (lt_of_le_of_lt ?_ hd')
  exact (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta hC)) (sq_nonneg _))

end ColdSheet.Three.Density
