/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Energy
import ColdSheet.Three.Before.TransportEnergy

/-! # L² force estimate on smooth positive-Jacobian lifts -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three
variable {Γ : Potential} {K X Y : Field} {M : ℝ}

private lemma convolution_sub (hg : IsGreen Γ K) {a b : Potential}
    (ha : Periodic3 a) (hca : Continuous a) (hb : Periodic3 b) (hcb : Continuous b) :
    convolution K (a-b) = convolution K a - convolution K b := by
  have hi {r : Potential} (hr : Periodic3 r) (hc : Continuous r) (x : E) :
      Integrable (fun z => r (x-z) • K z) dq := by
    obtain ⟨C,hC⟩ := hr.bounded hc
    have hm : Continuous (fun z => r (x-z)) := hc.comp (continuous_const.sub continuous_id)
    exact hg.2.2.2.1.bdd_smul C hm.aestronglyMeasurable (Eventually.of_forall fun _ => hC _)
  funext x
  simp only [convolution,Pi.sub_apply,sub_smul]
  rw [integral_sub (hi ha hca x) (hi hb hcb x)]

private lemma pair_change (hl : Lift X) (hc : ContDiff ℝ ∞ X) (hj : ∀ q, 0 < jac X q)
    (hl' : Lift Y) (hc' : ContDiff ℝ ∞ Y) (hj' : ∀ q, 0 < jac Y q)
    {P : Potential} (hp : Periodic3 P) (hd : Continuous P) :
    (∫ x, P x * (rho Y x - rho X x) ∂dq) = ∫ q, P (Y q) - P (X q) ∂dq := by
  have hX := hl.bijective hc hj
  have hY := hl'.bijective hc' hj'
  have hix : Integrable (fun x => rho X x * P x) dq :=
    integrable_dq_cont ((rho_smooth hc hj hX).continuous.mul hd)
  have hiy : Integrable (fun x => rho Y x * P x) dq :=
    integrable_dq_cont ((rho_smooth hc' hj' hY).continuous.mul hd)
  have he (x : E) : P x * (rho Y x - rho X x) = rho Y x * P x - rho X x * P x := by ring
  simp_rw [he]
  rw [integral_sub hiy hix, integral_sub (f := fun q => P (Y q)) (g := fun q => P (X q))
    (integrable_dq_cont (hd.comp hc'.continuous)) (integrable_dq_cont (hd.comp hc.continuous)),
    integral_rho hl' (hc'.differentiable (by simp)) hY hj' hp,
    integral_rho hl (hc.differentiable (by simp)) hX hj hp]
  rfl

theorem eulerian_energy (hg : IsGreen Γ K)
    (hl : Lift X) (hc : ContDiff ℝ ∞ X) (hj : ∀ q, 0 < jac X q)
    (hl' : Lift Y) (hc' : ContDiff ℝ ∞ Y) (hj' : ∀ q, 0 < jac Y q)
    (hM : 0 ≤ M) (hb : ∀ x, rho X x ≤ M)
    (hL : ∀ x, ‖fderiv ℝ (convolution K (rho X)) x‖ ≤ M)
    (hL' : ∀ x, ‖fderiv ℝ (convolution K (rho Y)) x‖ ≤ M) :
    (∫ q, ‖convolution K (rho X) (X q) - convolution K (rho Y) (X q)‖^2 ∂dq)
      ≤ (5*M^2) * (∫ q, ‖X q-Y q‖^2 ∂dq) := by
  let r := rho X - rho Y
  have hX := hl.bijective hc hj
  have hY := hl'.bijective hc' hj'
  have hx := hl.rho_periodic hX
  have hy := hl'.rho_periodic hY
  have hs := rho_smooth hc hj hX
  have hs' := rho_smooth hc' hj' hY
  have hr : Periodic3 r := by
    intro p q h
    simp only [r,Pi.sub_apply,hx p q h,hy p q h]
  have hrc : ContDiff ℝ ∞ r := hs.sub hs'
  have hW : convolution K r = convolution K (rho X) - convolution K (rho Y) :=
    convolution_sub hg hx hs.continuous hy hs'.continuous
  have hD : Differentiable ℝ (convolution K r) :=
    fun x => (convolution_hasFDeriv hg hr hrc x).differentiableAt
  have hP : Differentiable ℝ (spatialPotential Γ r) :=
    fun x => (spatialPotential_hasFDeriv hg hr hrc x).1.differentiableAt
  have hWb (x : E) : ‖fderiv ℝ (convolution K r) x‖ ≤ 2*M := by
    rw [hW,fderiv_sub (convolution_hasFDeriv hg hx hs x).differentiableAt
      (convolution_hasFDeriv hg hy hs' x).differentiableAt,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hL x) (hL' x))
  have ht (x : E) : (coords (fderiv ℝ (convolution K r) x)).trace = rho Y x-rho X x := by
    rw [convolution_trace hg hr hrc]
    unfold r
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_dq_cont hs.continuous) (integrable_dq_cont hs'.continuous),
      rho_mass hl (hc.differentiable (by simp)) hX hj,
      rho_mass hl' (hc'.differentiable (by simp)) hY hj',sub_self,zero_sub,neg_sub]
  have he := energy_div (spatialPotential_periodic hr) hP (convolution_periodic hr) hD
    (spatialPotential_entry hg hr hrc) hWb (hs'.continuous.sub hs.continuous) ht
  have hpair := he.trans (pair_change hl hc hj hl' hc' hj'
    (spatialPotential_periodic hr) hP.continuous)
  have h := field_energy_le hl hc hj hb hc'.continuous hM hP (convolution_periodic hr) hD
    (spatialPotential_gradient hg hr hrc) hWb hpair
  rw [hW] at h
  exact h

private lemma norm_field_sub (f g : Field) (hd : Differentiable ℝ g)
    (_hM : 0 ≤ M) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (x y : E) :
    ‖f x - g y‖^2 ≤ 2*‖f x-g x‖^2 + (2*M^2)*‖x-y‖^2 := by
  have h := (norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (g y)).trans
    (add_le_add le_rfl (lip_deriv hd hL y x))
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hh,sq_nonneg (‖f x-g x‖-M*‖x-y‖)]

theorem force_energy (hg : IsGreen Γ K)
    (hl : Lift X) (hc : ContDiff ℝ ∞ X) (hj : ∀ q, 0 < jac X q)
    (hl' : Lift Y) (hc' : ContDiff ℝ ∞ Y) (hj' : ∀ q, 0 < jac Y q)
    (hM : 0 ≤ M) (hb : ∀ x, rho X x ≤ M)
    (hL : ∀ x, ‖fderiv ℝ (convolution K (rho X)) x‖ ≤ M)
    (hL' : ∀ x, ‖fderiv ℝ (convolution K (rho Y)) x‖ ≤ M) :
    (∫ q, ‖F K X q-F K Y q‖^2 ∂dq) ≤ (12*M^2) * (∫ q, ‖X q-Y q‖^2 ∂dq) := by
  have hX := hl.bijective hc hj
  have hY := hl'.bijective hc' hj'
  let f := convolution K (rho X)
  let g := convolution K (rho Y)
  have hf : Differentiable ℝ f := fun x => (convolution_hasFDeriv hg (hl.rho_periodic hX)
    (rho_smooth hc hj hX) x).differentiableAt
  have hgy : Differentiable ℝ g := fun x => (convolution_hasFDeriv hg (hl'.rho_periodic hY)
    (rho_smooth hc' hj' hY) x).differentiableAt
  have h₁ : Integrable (fun q => ‖f (X q)-g (Y q)‖^2) dq :=
    integrable_dq_cont (((hf.continuous.comp hc.continuous).sub
      (hgy.continuous.comp hc'.continuous)).norm.pow 2)
  have h₂ : Integrable (fun q => ‖f (X q)-g (X q)‖^2) dq :=
    integrable_dq_cont (((hf.continuous.comp hc.continuous).sub
      (hgy.continuous.comp hc.continuous)).norm.pow 2)
  have h₃ : Integrable (fun q => ‖X q-Y q‖^2) dq :=
    integrable_dq_cont ((hc.continuous.sub hc'.continuous).norm.pow 2)
  have h := integral_mono h₁ ((h₂.const_mul 2).add (h₃.const_mul (2*M^2)))
    (fun q => norm_field_sub f g hgy hM hL' (X q) (Y q))
  simp only [Pi.add_apply] at h
  rw [integral_add (h₂.const_mul _) (h₃.const_mul _),integral_const_mul,integral_const_mul] at h
  have he := eulerian_energy hg hl hc hj hl' hc' hj' hM hb hL hL'
  rw [force_convolution hg hl hc hj hX,force_convolution hg hl' hc' hj' hY]
  refine h.trans ?_
  unfold f g
  linarith only [he]

end ColdSheet.Three
