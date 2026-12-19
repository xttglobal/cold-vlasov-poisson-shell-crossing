/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Calculus

/-! The common shift of observation and label. At a coarse scale, subtract
the force derivative times the second difference of the observation.
The two Taylor remainders only see the mixed increment, even when the
shift is larger than the physical radius of the annulus. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

variable {C M l : ℝ} {n k j : ℕ} {q u v : E} {Y : Field}

def fluct (k : ℕ) (Y : Field) (q v u : E) : E :=
  shell k (Y (q+v)-Y (u+v)) - shell k (Y q-Y u) +
    (shell k (Y (q-v)-Y u) - shell k (Y q-Y (u+v))) -
      fderiv ℝ (shell k) (Y q-Y (u+v)) (secondDiff Y q v)

private lemma int_five {a b c d e : E → E} (ha : Integrable a dq) (hb : Integrable b dq)
    (hc : Integrable c dq) (hd : Integrable d dq) (he : Integrable e dq) :
    (∫ u, a u - b u + (c u - d u) - e u ∂dq) =
    (∫ u, a u ∂dq) - (∫ u, b u ∂dq) + ((∫ u, c u ∂dq) - (∫ u, d u ∂dq)) -
      (∫ u, e u ∂dq) := by
  have hi : Integrable (fun u => a u - b u) dq := ha.sub hb
  have hj : Integrable (fun u => c u - d u) dq := hc.sub hd
  have hh : Integrable (fun u => a u - b u + (c u - d u)) dq := hi.add hj
  rw [integral_sub hh he,integral_add hi hj,integral_sub ha hb,integral_sub hc hd]

lemma fluct_integral (h : Model Y l M n) (k : ℕ) (q v : E) :
    (∫ u, fluct k Y q v u ∂dq) =
      secondDiff (F (shell k) Y) q v - D k Y q (secondDiff Y q v) := by
  have hc (p : E) : Continuous (fun u => shell k (Y p-Y u)) :=
    (shell_smooth k).continuous.comp (continuous_const.sub h.smooth.continuous)
  have hs : Continuous (fun u : E => u+v) := continuous_id.add continuous_const
  have ht (p : E) : (∫ u, shell k (Y p-Y (u+v)) ∂dq) = F (shell k) Y p :=
    int_shift (shift_kernel h.lift (Kernel.periodic_per _) p) (hc p) v
  have hd : Continuous (fun u => fderiv ℝ (shell k) (Y q-Y u) (secondDiff Y q v)) :=
    ((deriv_cont k).comp (continuous_const.sub h.smooth.continuous)).clm_apply continuous_const
  have hi (p : E) : Integrable (fun u => shell k (Y p-Y (u+v))) dq :=
    integrable_dq_cont ((hc p).comp hs)
  have hj : Integrable (fun u => fderiv ℝ (shell k) (Y q-Y (u+v)) (secondDiff Y q v)) dq :=
    integrable_dq_cont (hd.comp hs)
  have hp : Periodic3 (fun u => fderiv ℝ (shell k) (Y q-Y u) (secondDiff Y q v)) := by
    intro x y he
    dsimp only
    rw [show fderiv ℝ (shell k) (Y q-Y x) = fderiv ℝ (shell k) (Y q-Y y) from
      shift_kernel h.lift (Kernel.periodic_per _).derivative q x y he]
  have he : (∫ u, fderiv ℝ (shell k) (Y q-Y (u+v)) (secondDiff Y q v) ∂dq) =
      ∫ u, fderiv ℝ (shell k) (Y q-Y u) (secondDiff Y q v) ∂dq := int_shift hp hd v
  unfold fluct
  rw [int_five (hi (q+v)) (integrable_dq_cont (hc q)) (integrable_dq_cont (hc (q-v))) (hi q) hj,
    ht,ht,he,D_apply h]
  simp only [secondDiff,two_smul]
  unfold F
  abel

lemma fluct_bound (b : Bounds C) (hm : 1 ≤ M)
    {w x y z e : E} {d : ℝ} (he : e = (w-x) + (y-z))
    (h₁ : ‖w-x‖ ≤ 2*M*scale j) (h₂ : ‖y-z‖ ≤ 2*M*scale j)
    (h₃ : ‖x-z‖ ≤ 2*M*scale j) (h₄ : ‖w-x‖ ≤ d) (h₅ : ‖y-z‖ ≤ d) (k : ℕ) :
    ‖shell k w - shell k x + (shell k y - shell k z) - fderiv ℝ (shell k) z e‖ ≤
      3*(osc C M k j * d) := by
  let a := fderiv ℝ (shell k) x
  let c := fderiv ℝ (shell k) z
  let r := shell k w - shell k x - a (w-x)
  let s := shell k y - shell k z - c (y-z)
  have hbad : ‖(a-c) (w-x)‖ ≤ osc C M k j * d :=
    ((a-c).le_opNorm _).trans (mul_le_mul (derivative_osc b hm k h₃)
      h₄ (norm_nonneg _) (osc_nonneg b hm _ _))
  have hr := (taylor b hm k h₁).trans (mul_le_mul_of_nonneg_left h₄ (osc_nonneg b hm _ _))
  have hs := (taylor b hm k h₂).trans (mul_le_mul_of_nonneg_left h₅ (osc_nonneg b hm _ _))
  have hx : shell k w - shell k x + (shell k y - shell k z) - fderiv ℝ (shell k) z e =
      r+s+(a-c) (w-x) := by
    rw [he,map_add,ContinuousLinearMap.sub_apply]
    unfold r s a c
    abel
  rw [hx]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hr hs)) hbad).trans_eq (by ring))

lemma flip_hit (h : Model Y l M n) (k : ℕ) (q u v : E)
    (hh : hit Y k q u ∨ hit Y k (q+v) (u+v)) : td q u ≤ scale (k-n) := by
  rcases hh with h₁|h₁
  · exact h.close h₁
  · rw [←td_add q u v]; exact h.close h₁

lemma inc_bound (h : Model Y l M n) (hv : ‖v‖ ≤ scale j) (q : E) :
    ‖Y (q+v)-Y q‖ ≤ M*scale j :=
  (h.lip _ _).trans (mul_le_mul_of_nonneg_left
    (by rw [add_sub_cancel_left]; exact hv) (zero_le_one.trans h.one))

lemma fluct_at (h : Model Y l M n) (b : Bounds C) (hv : ‖v‖ ≤ scale j) (hk : k-n ≤ j)
    (hu : hit Y k q u ∨ hit Y k (q+v) (u+v) ∨ hit Y k (q-v) u ∨ hit Y k q (u+v)) :
    ‖fluct k Y q v u‖ ≤ 3*(osc C M k j *
      (20 * scale j * (√(scale (k-n) / scale j) * env Y j))) := by
  let d := scale j * (10 * (√(scale (k-n) / scale j) * env Y j))
  let a := Y (q+v)-Y q - (Y (u+v)-Y u)
  let c := Y q-Y (q-v) - (Y (u+v)-Y u)
  have ht : ‖a-c‖ ≤ d := by
    have hu' := (lift_diff_le_modulus h.lift h.smooth.continuous (scale_pos j) q v hv)
    have hm := env_large h.lift h.smooth (le_refl j)
    rw [div_self (scale_pos j).ne',sqrt_one,one_mul] at hm
    have hr := one_le_div (scale_pos j) |>.mpr (scale_anti hk)
    have hr' : 1 ≤ √(scale (k-n) / scale j) := by simpa using Real.sqrt_le_sqrt hr
    have hr'' := mul_le_mul_of_nonneg_right hr' (env_nonneg Y j)
    rw [show a-c = secondDiff Y q v by unfold a c secondDiff; rw [two_smul]; abel]
    exact hu'.trans (mul_le_mul_of_nonneg_left (by linarith only [hm,hr'',env_nonneg Y j])
      (scale_pos _).le)
  have hd : 0 ≤ d := (norm_nonneg _).trans ht
  have he : ‖a‖ ≤ d ∨ ‖c‖ ≤ d := by
    rcases hu with h₁|h₁|h₁|h₁
    · exact Or.inl (mixed h.lift h.smooth hk (h.close h₁) hv)
    · exact Or.inl (mixed h.lift h.smooth hk (flip_hit h k q u v (Or.inr h₁)) hv)
    · have hm := mixed h.lift h.smooth hk (h.close h₁) hv
      rw [sub_add_cancel] at hm; exact Or.inr hm
    · have hh : hit Y k (q-v+v) (u+v) := by rwa [sub_add_cancel]
      have hm := mixed h.lift h.smooth hk (flip_hit h k (q-v) u v (Or.inr hh)) hv
      rw [sub_add_cancel] at hm; exact Or.inr hm
  have ha : ‖a‖ ≤ 2*d ∧ ‖c‖ ≤ 2*d := by
    have ha' := norm_sub_le_norm_sub_add_norm_sub a c 0
    have hc' := norm_sub_le_norm_sub_add_norm_sub c a 0
    rw [norm_sub_rev c a] at hc'
    simp only [sub_zero] at ha' hc'
    rcases he with h₁|h₁ <;> constructor <;> linarith only [h₁,ha',hc',ht,hd]
  have hm : ‖Y q-Y (q-v)‖ ≤ M*scale j := by
    simpa only [sub_add_cancel] using inc_bound h hv (q-v)
  have hs := inc_bound h hv u
  have hs' := inc_bound h hv q
  rw [fluct,show 20 * scale j * (√(scale (k-n) / scale j) * env Y j) = 2*d by unfold d; ring]
  apply fluct_bound b h.one
  · unfold secondDiff; rw [two_smul]; abel
  · rw [sub_sub_sub_comm]
    linarith only [norm_sub_le (Y (q+v)-Y q) (Y (u+v)-Y u),hs,hs']
  · rw [norm_sub_rev,sub_sub_sub_comm]
    linarith only [norm_sub_le (Y q-Y (q-v)) (Y (u+v)-Y u),hs,hm]
  · rw [sub_sub_sub_cancel_left]
    linarith only [hs,norm_nonneg (Y (u+v)-Y u)]
  · rw [sub_sub_sub_comm]; exact ha.1
  · rw [norm_sub_rev,sub_sub_sub_comm]; exact ha.2

theorem coarse (h : Model Y l M n) (b : Bounds C) (hv : ‖v‖ ≤ scale j) (hk : k-n ≤ j) (q : E) :
    ‖secondDiff (F (shell k) Y) q v - D k Y q (secondDiff Y q v)‖ ≤
      3840*M*C/l * loss n * (scale j * env Y j) * blur k j := by
  have hp := (h.sparse k q).or (((h.sparse k (q+v)).add (h.hit_per _ _) v).or
    ((h.sparse k (q-v)).or ((h.sparse k q).add (h.hit_per _ _) v)))
  have he (u : E) (hu : fluct k Y q v u ≠ 0) :
      hit Y k q u ∨ hit Y k (q+v) (u+v) ∨ hit Y k (q-v) u ∨ hit Y k q (u+v) := by
    by_contra! hh
    apply hu
    rw [fluct,(shell_vanish hh.1).1,(shell_vanish hh.2.1).1,(shell_vanish hh.2.2.1).1,
      (shell_vanish hh.2.2.2).1,(shell_vanish hh.2.2.2).2]
    simp
  have ho := osc_nonneg b h.one k j
  have he₀ := env_nonneg Y j
  have hs := scale_pos j
  have hr := scale_pos k
  have hm := zero_lt_one.trans_le h.one
  have hc := b.pos
  have hl := h.pos
  rw [←fluct_integral h]
  refine (hp.bound (f := fluct k Y q v) (by positivity) (fun u hu =>
    ⟨he u hu,fluct_at h b hv hk (he u hu)⟩)).trans ?_
  have hb := mul_le_mul_of_nonneg_left (blurred k n j)
    (by positivity : 0 ≤ 3840*M*C/l*(scale j * env Y j))
  unfold osc
  calc
    _ = 3840*M*C/l*(scale j*env Y j) *
        (√(scale (k-n) / scale j) * min 1 (scale j / scale k)) := by field_simp; ring
    _ ≤ _ := hb.trans_eq (by ring)

end ColdSheet.Three.Scale
