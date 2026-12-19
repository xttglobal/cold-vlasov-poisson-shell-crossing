/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Construction
import ColdSheet.Three.Kernel.Distribution

/-! # The three-dimensional periodic Green function and force

The potential is the compact radial pole plus a smooth even correction.
The force is defined at the lattice points by the odd representative. -/
noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Kernel

theorem test_sum {ψ : Potential} (hψ : ContDiff ℝ ∞ ψ) :
    ψ 0 + (∫ x, per R x * ψ x ∂dq) + (∫ x, laplacian T x * ψ x ∂dq) =
      ψ 0 - ∫ x, ψ x ∂dq := by
  have hr : Integrable (fun x => per R x * ψ x) dq :=
    integrable_dq_cont (per_R_smooth.continuous.mul hψ.continuous)
  have ht : Integrable (fun x => laplacian T x * ψ x) dq :=
    integrable_dq_cont ((lap_smooth T_smooth).continuous.mul hψ.continuous)
  rw [add_assoc, ← integral_add hr ht]
  simp_rw [← add_mul, T_lap, neg_one_mul, integral_neg, sub_eq_add_neg]

theorem potential_test (ψ : Potential) (hp : Periodic3 ψ) (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, potential x * laplacian ψ x ∂dq) = ψ 0 - ∫ x, ψ x ∂dq := by
  have hl := (lap_smooth hψ).continuous
  have hu : Integrable (fun x => per U x * laplacian ψ x) dq :=
    test_integrable prod (per_integrable U_measurable U_integrable) (lap_periodic hp) hl
  have ht : Integrable (fun x => T x * laplacian ψ x) dq :=
    integrable_dq_cont (T_smooth.continuous.mul hl)
  simp only [potential, Pi.add_apply, add_mul]
  rw [integral_add hu ht, (per_green hp hψ).1,
    (periodic_green T_periodic T_smooth hp hψ).1, test_sum hψ]

theorem field_test (ψ : Potential) (hp : Periodic3 ψ) (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x, ⟪field x, gradient ψ x⟫ ∂dq) = ψ 0 - ∫ x, ψ x ∂dq := by
  have hl := (gradient_smooth hψ).continuous
  have hw : Integrable (fun x => ⟪per W x, gradient ψ x⟫) dq :=
    test_integrable dot (per_integrable W_measurable W_integrable) (gradient_periodic hp) hl
  have ht : Integrable (fun x => ⟪-gradient T x, gradient ψ x⟫) dq :=
    integrable_dq_cont ((gradient_smooth T_smooth).continuous.neg.inner hl)
  simp only [field, Pi.add_apply, Pi.neg_apply, inner_add_left]
  rw [integral_add hw ht, (per_green hp hψ).2,
    (periodic_green T_periodic T_smooth hp hψ).2, test_sum hψ]

theorem constructed_green : IsGreen potential field :=
  ⟨potential_periodic, field_periodic, potential_integrable, field_integrable, potential_mean,
    potential_test, field_gradient, field_odd, field_test, field_split, field_bounds⟩

end ColdSheet.Three.Kernel

namespace ColdSheet.Three

theorem greenExists : GreenExists := ⟨Kernel.potential, Kernel.field, Kernel.constructed_green⟩

end ColdSheet.Three
