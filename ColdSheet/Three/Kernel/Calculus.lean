/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Flux

/-! Scalar calculus on the periodic cover. -/
noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Kernel

def D (i : Fin 3) (f : Potential) : Potential := fun x => fderiv ℝ f x (frame i)

theorem D_smooth {f : Potential} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem D_periodic {f : Potential} (hp : Periodic3 f) (i : Fin 3) :
    Periodic3 (D i f) :=
  fun x y h => by rw [D, D, hp.derivative x y h]

theorem D_second {f : Potential} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : E) :
    D i (D i f) x = fderiv ℝ (fderiv ℝ f) x (frame i) (frame i) := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (frame i)
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (L ∘ fderiv ℝ f) x (frame i) = _
  rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

theorem lap_D {f : Potential} (hf : ContDiff ℝ ∞ f) (x : E) :
    laplacian f x = ∑ i, D i (D i f) x := by simp_rw [lap_frame, D_second hf]

theorem lap_smooth {f : Potential} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (laplacian f) := by
  rw [show laplacian f = fun x => ∑ i, D i (D i f) x from funext (lap_D hf)]
  exact ContDiff.sum fun i _ => D_smooth (D_smooth hf i) i

theorem lap_periodic {f : Potential} (hp : Periodic3 f) : Periodic3 (laplacian f) := by
  intro x y he
  rw [lap_frame, lap_frame, hp.derivative.derivative x y he]

theorem lap_mean {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) :
    (∫ x, laplacian f x ∂dq) = 0 := by
  simp_rw [lap_D hf]
  rw [integral_finsetSum _ fun i _ =>
    integrable_dq_cont (D_smooth (D_smooth hf i) i).continuous]
  exact Finset.sum_eq_zero fun i _ =>
    integral_direction_dq (D_periodic hp i) (D_smooth hf i) (frame i)

theorem gradient_smooth {f : Potential} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (hf.fderiv_right (by simp))

theorem gradient_periodic {f : Potential} (hp : Periodic3 f) : Periodic3 (gradient f) :=
  fun x y he => by rw [gradient, gradient, hp.derivative x y he]

theorem inner_D (f g : Potential) (x : E) :
    ⟪-gradient f x, gradient g x⟫ = -∑ i, D i f x * D i g x := by
  rw [inner_neg_left, ← frame.sum_inner_mul_inner (gradient f x) (gradient g x)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (gradient g x) (frame i), inner_gradient_left, inner_gradient_left]
  rfl

theorem lap_const_sub {f : Potential} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : E) :
    laplacian (fun z => f z - c) x = laplacian f x := by
  change laplacian (f - (fun _ : E => c) : Potential) x = _
  rw [(contDiffAt_infty.mp hf.contDiffAt 2).laplacian_sub contDiffAt_const,
    laplacian_const, Pi.zero_apply, sub_zero]

end ColdSheet.Three.Kernel
