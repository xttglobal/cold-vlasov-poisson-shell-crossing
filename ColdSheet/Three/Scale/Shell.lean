/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Profile
import ColdSheet.Three.Scale.Model

/-! Periodic annuli and the two consecutive trace terms. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry
open Kernel
open scoped Matrix

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

def rescale (d k : ℕ) (f : E → V) (x : E) :=
  (scale k)⁻¹ ^ d • f ((scale k)⁻¹ • x)

def tail (k : ℕ) : Field := per (rescale 2 k W)
def shell (k : ℕ) : Field := per (rescale 2 k shape)
def charge (k : ℕ) : Potential := per (rescale 3 k R)

lemma rescale_cut (d k : ℕ) (f : E → V) (x : E) :
    rescale d k (cut d (1/2) f) x = rescale d k f x - rescale d (k+1) f x := by
  have he : (scale (k+1))⁻¹ = (scale k)⁻¹ * (1/2:ℝ)⁻¹ := by
    rw [scale_succ,inv_div]; ring
  simp only [rescale,cut,Pi.sub_apply,Pi.smul_apply,smul_sub,smul_smul,he,mul_pow,
    mul_comm (1/2:ℝ)⁻¹]

lemma shell_eq (k : ℕ) (x : E) : shell k x = tail k x - tail (k+1) x :=
  rescale_cut _ _ _ _

lemma rescale_out {f : E → V} (h : ∀ x, 1/4 < ‖x‖ → f x = 0)
    (d k : ℕ) (x : E) (hx : 1/4 < ‖x‖) : rescale d k f x = 0 := by
  have hu : 1/4 < ‖(scale k)⁻¹ • x‖ := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le]
    exact hx.trans_le (le_mul_of_one_le_left (norm_nonneg _)
      ((one_le_inv₀ (scale_pos k)).mpr (scale_one k)))
  rw [rescale,h _ hu,smul_zero]

lemma rescale_smooth {f : E → V} (h : ContDiff ℝ ∞ f)
    (d k : ℕ) : ContDiff ℝ ∞ (rescale d k f) :=
  by unfold rescale; fun_prop

lemma rescale_d (f : E → V) (d k : ℕ) :
    fderiv ℝ (rescale d k f) = rescale (d+1) k (fderiv ℝ f) := by
  funext x
  change fderiv ℝ ((scale k)⁻¹ ^ d • (fun y : E => f ((scale k)⁻¹ • y))) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,smul_smul,rescale,pow_succ]

lemma per_d {f : E → V} (h : ∀ x, 1/4 < ‖x‖ → f x = 0) :
    fderiv ℝ (per f) = per (fderiv ℝ f) := by
  funext x
  let y := center (proj x)
  have hy : y ∈ centered := by
    change td y 0 = ‖y‖
    unfold y td
    rw [proj_center,center_norm]; rfl
  have he := per_translate h hy (show proj y = proj x from proj_center _)
  rw [he.fderiv_eq,fderiv_comp_add_right,show x+(y-x) = y by abel]; rfl

lemma per_smooth {f : E → V} (h : ∀ x, 1/4 < ‖x‖ → f x = 0)
    (hc : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (per f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨y,hy,he⟩ := centered_rep x
  have h' : ContDiff ℝ ∞ (fun z => f (z+(y-x))) := hc.comp (contDiff_id.add contDiff_const)
  exact h'.contDiffAt.congr_of_eventuallyEq (per_translate h hy he)

lemma deriv_out {f : E → V} (h : ∀ x, 1/4 < ‖x‖ → f x = 0)
    (x : E) (hx : 1/4 < ‖x‖) : fderiv ℝ f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact h y hy
  rw [he.fderiv_eq,fderiv_const_apply]

lemma rescale_norm {f : E → V} (h : ∀ x, ‖f x‖ ≤ C)
    (d k : ℕ) (x : E) : ‖per (rescale d k f) x‖ ≤ C / scale k ^ d := by
  rw [per,rescale,norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (scale_pos _).le) _),
    inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h _) (inv_nonneg.mpr (pow_nonneg (scale_pos _).le _))

lemma rescale_vanish {f : E → V} (h : ∀ x, 1/4 < ‖x‖ → f x = 0)
    (d k : ℕ) (x : E) (hx : scale k < td x 0) : per (rescale d k f) x = 0 := by
  have hp : 1/4 < ‖(scale k)⁻¹ • center (proj x)‖ := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (scale_pos _).le,center_norm,
      lt_inv_mul_iff₀ (scale_pos k)]
    linarith only [hx,scale_pos k]
  rw [per,rescale,h _ hp,smul_zero]

lemma shell_smooth (k : ℕ) : ContDiff ℝ ∞ (shell k) :=
  per_smooth (rescale_out shape_out _ _) (rescale_smooth shape_smooth _ _)

lemma charge_smooth (k : ℕ) : ContDiff ℝ ∞ (charge k) :=
  per_smooth (rescale_out (fun _ => R_outside) _ _) (rescale_smooth R_smooth _ _)

lemma shell_odd (k : ℕ) (x : E) : shell k (-x) = -shell k x := by
  let y := center (proj x)
  have hy : -y ∈ centered := by
    change td (-y) 0 = ‖-y‖
    rw [norm_neg,←norm_wrap,sub_zero,←zero_sub y,norm_wrap,td_comm]
    unfold y td
    rw [proj_center,center_norm]; rfl
  have he : proj (-y) = proj (-x) := by
    rw [← zero_sub y,←zero_sub x,proj_sub,proj_sub,show proj y = proj x from proj_center _]
  rw [shell,periodic_per _ (-x) (-y) he.symm,(per_centered (rescale_out shape_out 2 k) hy).eq_of_nhds]
  change rescale 2 k shape (-y) = -rescale 2 k shape y
  rw [rescale,rescale,smul_neg,shape_odd,smul_neg]

lemma shell_D (k : ℕ) : fderiv ℝ (shell k) = per (rescale 3 k (fderiv ℝ shape)) := by
  rw [shell,per_d (rescale_out shape_out _ _),rescale_d]

lemma shell_DD (k : ℕ) : fderiv ℝ (fderiv ℝ (shell k)) =
    per (rescale 4 k (fderiv ℝ (fderiv ℝ shape))) := by
  rw [shell_D,per_d (rescale_out (deriv_out shape_out) _ _),rescale_d]

lemma shell_sym (k : ℕ) (x : E) : (coords (fderiv ℝ (shell k) x))ᵀ =
    coords (fderiv ℝ (shell k) x) := by
  rw [shell_D,per,rescale,coords_scalar,Matrix.transpose_smul,shape_sym]

lemma shell_trace (k : ℕ) (x : E) :
    (coords (fderiv ℝ (shell k) x)).trace = charge (k+1) x - charge k x := by
  rw [shell_D,per,rescale,coords_scalar,Matrix.trace_smul,shape_trace,smul_neg]
  change -(rescale 3 k (cut 3 (1/2) R) (center (proj x))) = _
  rw [rescale_cut,neg_sub]; rfl

end ColdSheet.Three.Scale
