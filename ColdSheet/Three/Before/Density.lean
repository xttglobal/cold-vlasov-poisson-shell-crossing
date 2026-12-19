/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Cells
import ColdSheet.Three.Before.Inverse

/-! # The smooth transformed density, including its total mass -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ColdSheet.Three
variable {Y : Field}

def jac (Y : Field) (q : E) := (fderiv ℝ Y q).toLinearMap.det

def rho (Y : Field) : Potential := fun x => (jac Y (Function.invFun Y x))⁻¹

lemma Lift.jac_periodic (hl : Lift Y) : Periodic3 (jac Y) := by
  intro p q h
  have hz : proj (q-p) = 0 := by rw [proj_sub,h,sub_self]
  have he : (fun x => Y (x + (q-p))) = fun x => Y x + (q-p) :=
    funext fun x => hl.translate x _ hz
  have hd := congrArg (fun f => fderiv ℝ f p) he
  rw [fderiv_comp_add_right,add_comm p,sub_add_cancel,fderiv_add_const] at hd
  rw [jac,jac,hd]

lemma Lift.rho_periodic (hl : Lift Y) (hb : Function.Bijective Y) : Periodic3 (rho Y) := by
  intro p q h
  have he := (hl.inv hb) p q h
  have hm := congrArg proj he
  dsimp only at hm
  rw [proj_sub,proj_sub,h] at hm
  rw [rho,rho,hl.jac_periodic _ _ (sub_left_inj.mp hm)]

lemma jac_smooth (hc : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (jac Y) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ Y) := hc.fderiv_right (by simp)
  have h (i j : Fin 3) : ContDiff ℝ ∞ (fun x => coords (fderiv ℝ Y x) i j) := by
    simp_rw [coords_apply]
    let f : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact f.contDiff.comp (hd.clm_apply contDiff_const)
  have m (i j k l r s : Fin 3) := ((h i j).mul (h k l)).mul (h r s)
  have hJ : jac Y = fun x => (coords (fderiv ℝ Y x)).det := funext fun x => (coords_det _).symm
  rw [hJ]
  simp_rw [Matrix.det_fin_three]
  exact (((((m 0 0 1 1 2 2).sub (m 0 0 1 2 2 1)).sub (m 0 1 1 0 2 2)).add
    (m 0 1 1 2 2 0)).add (m 0 2 1 0 2 1)).sub (m 0 2 1 1 2 0)

lemma rho_smooth (hc : ContDiff ℝ ∞ Y) (hp : ∀ q, 0 < jac Y q)
    (hb : Function.Bijective Y) : ContDiff ℝ ∞ (rho Y) :=
  ((jac_smooth hc).comp (smooth_inverse hc hp hb)).inv fun _ => (hp _).ne'

lemma rho_image (hb : Function.Bijective Y) (q : E) : rho Y (Y q) = (jac Y q)⁻¹ := by
  rw [rho,Function.leftInverse_invFun hb.1 q]

lemma integral_rho {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hl : Lift Y) (hc : Differentiable ℝ Y) (hb : Function.Bijective Y)
    (hp : ∀ q, 0 < jac Y q) {g : E → G} (hg : Periodic3 g) :
    (∫ q, g (Y q) ∂dq) = ∫ x, rho Y x • g x ∂dq := by
  have hper : Periodic3 (fun x => rho Y x • g x) := by
    intro x y h
    change rho Y x • g x = rho Y y • g y
    rw [hl.rho_periodic hb x y h,hg x y h]
  rw [integral_lift hl hc hb hper]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change g (Y q) = |jac Y q| • rho Y (Y q) • g (Y q)
  rw [rho_image hb, abs_of_pos (hp q), smul_smul, mul_inv_cancel₀ (hp q).ne', one_smul]

lemma rho_mass (hl : Lift Y) (hc : Differentiable ℝ Y) (hb : Function.Bijective Y)
    (hp : ∀ q, 0 < jac Y q) : (∫ x, rho Y x ∂dq) = 1 := by
  have h := integral_rho hl hc hb hp (g := fun _ => (1:ℝ)) (fun _ _ _ => rfl)
  simpa using h.symm

end ColdSheet.Three
