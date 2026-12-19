/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The two Green identities, first for smooth functions. The same
coordinate argument applies to the Euclidean and periodic measures. -/
noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Kernel

variable {f g : Potential}

theorem periodic_parts (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    (hq : Periodic3 g) (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    (∫ x, f x * D i g x ∂dq) = -∫ x, D i f x * g x ∂dq := by
  have h : Periodic3 (f * g) := fun x y he => by
    rw [Pi.mul_apply, Pi.mul_apply, hp x y he, hq x y he]
  have he (x : E) : fderiv ℝ (f*g) x (frame i) = f x * D i g x + D i f x * g x := by
    rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (g x)]
    rfl
  have hu := integral_direction_dq h (hf.mul hg) (frame i)
  simp_rw [he] at hu
  rw [integral_add (f := fun x => f x * D i g x) (g := fun x => D i f x * g x)
    (integrable_dq_cont (hf.continuous.mul (D_smooth hg i).continuous))
    (integrable_dq_cont ((D_smooth hf i).continuous.mul hg.continuous))] at hu
  exact eq_neg_of_add_eq_zero_left hu

theorem compact_parts (hp : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    (∫ x, f x * D i g x) = -∫ x, D i f x * g x := by
  have hd : HasCompactSupport (D i f) := hp.fderiv_apply ℝ (frame i)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((D_smooth hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hd.mul_right)
    ((hf.continuous.mul (D_smooth hg i).continuous).integrable_of_hasCompactSupport hp.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hp.mul_right)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

/-- The frame computation needs only two scalar integrations by parts. -/
theorem frame_parts {μ : Measure E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : ∀ i, Integrable (fun x => f x * D i (D i g) x) μ)
    (hb : ∀ i, Integrable (fun x => D i f x * D i g x) μ)
    (hc : ∀ i, Integrable (fun x => D i (D i f) x * g x) μ)
    (h₁ : ∀ i, (∫ x, f x * D i (D i g) x ∂μ) = -∫ x, D i f x * D i g x ∂μ)
    (h₂ : ∀ i, (∫ x, D i f x * D i g x ∂μ) = -∫ x, D i (D i f) x * g x ∂μ) :
    (∫ x, f x * laplacian g x ∂μ) = (∫ x, laplacian f x * g x ∂μ) ∧
    (∫ x, ⟪-gradient f x, gradient g x⟫ ∂μ) = ∫ x, laplacian f x * g x ∂μ := by
  simp_rw [lap_D hg, lap_D hf, Finset.mul_sum, Finset.sum_mul, inner_D]
  rw [integral_neg, integral_finsetSum _ (fun i _ => ha i),
    integral_finsetSum _ (fun i _ => hb i), integral_finsetSum _ (fun i _ => hc i)]
  simp_rw [h₁, h₂, neg_neg, Finset.sum_neg_distrib, neg_neg]
  simp

theorem periodic_green (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    (hq : Periodic3 g) (hg : ContDiff ℝ ∞ g) :
    (∫ x, f x * laplacian g x ∂dq) = (∫ x, laplacian f x * g x ∂dq) ∧
    (∫ x, ⟪-gradient f x, gradient g x⟫ ∂dq) = ∫ x, laplacian f x * g x ∂dq := by
  apply frame_parts hf hg
  · exact fun i => integrable_dq_cont (hf.continuous.mul (D_smooth (D_smooth hg i) i).continuous)
  · exact fun i => integrable_dq_cont ((D_smooth hf i).continuous.mul (D_smooth hg i).continuous)
  · exact fun i => integrable_dq_cont ((D_smooth (D_smooth hf i) i).continuous.mul hg.continuous)
  · exact fun i => periodic_parts hp hf (D_periodic hq i) (D_smooth hg i) i
  · exact fun i => periodic_parts (D_periodic hp i) (D_smooth hf i) hq hg i

theorem compact_green (hp : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, f x * laplacian g x) = (∫ x, laplacian f x * g x) ∧
    (∫ x, ⟪-gradient f x, gradient g x⟫) = ∫ x, laplacian f x * g x := by
  have hd (i) : HasCompactSupport (D i f) := hp.fderiv_apply ℝ (frame i)
  have hdd (i) : HasCompactSupport (D i (D i f)) := (hd i).fderiv_apply ℝ (frame i)
  apply frame_parts hf hg
  · exact fun i => (hf.continuous.mul (D_smooth (D_smooth hg i) i).continuous).integrable_of_hasCompactSupport
      hp.mul_right
  · exact fun i => ((D_smooth hf i).continuous.mul (D_smooth hg i).continuous).integrable_of_hasCompactSupport
      (hd i).mul_right
  · exact fun i => ((D_smooth (D_smooth hf i) i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hdd i).mul_right
  · exact fun i => compact_parts hp hf (D_smooth hg i) i
  · exact fun i => compact_parts (hd i) (D_smooth hf i) hg i

end ColdSheet.Three.Kernel
