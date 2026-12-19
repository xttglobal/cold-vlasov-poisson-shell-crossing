/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Parametrix
import ColdSheet.Three.Kernel.Bounds

/-! Fix the additive constant, differentiate away from the pole, and use
the odd representative of the field on the lattice. -/
noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

def mean : ℝ := ∫ x, per U x + S x ∂dq
def T : Potential := fun x => S x - mean
def potential : Potential := per U + T
def field : Field := per W + (-gradient T)

theorem T_smooth : ContDiff ℝ ∞ T := S_smooth.sub contDiff_const
theorem T_periodic : Periodic3 T := fun x y h => congrArg (· - mean) (S_periodic x y h)
theorem T_even (z : E) : T (-z) = T z := congrArg (· - mean) (S_even z)
theorem T_lap (z : E) : per R z + laplacian T z = -1 := by
  unfold T
  rw [lap_const_sub S_smooth, S_lap]

theorem potential_periodic : Periodic3 potential := by
  intro x y h
  rw [potential, Pi.add_apply, Pi.add_apply, periodic_per U x y h, T_periodic x y h]

theorem field_periodic : Periodic3 field := by
  intro x y h
  simp only [field, Pi.add_apply, Pi.neg_apply, periodic_per W x y h,
    gradient_periodic T_periodic x y h]

theorem potential_integrable : Integrable potential dq :=
  (per_integrable U_measurable U_integrable).add (integrable_dq_cont T_smooth.continuous)

theorem field_integrable : Integrable field dq :=
  (per_integrable W_measurable W_integrable).add
    (integrable_dq_cont (gradient_smooth T_smooth).continuous.neg)

theorem potential_mean : (∫ x, potential x ∂dq) = 0 := by
  have hu : Integrable (fun x => per U x + S x) dq :=
    (per_integrable U_measurable U_integrable).add (integrable_dq_cont S_smooth.continuous)
  have he : potential = (fun x => (per U x + S x) - mean) := by
    funext x
    rw [potential, Pi.add_apply, T, add_sub_assoc]
  rw [he, integral_sub hu (integrable_const mean)]
  simp [mean]

theorem gradient_odd {f : Potential} (h : ∀ x, f (-x) = f x) (z : E) :
    gradient f (-z) = -gradient f z := by
  have he : (fun x => f ((-1:ℝ) • x)) = f := funext fun z => by rw [neg_one_smul, h]
  have hd := fderiv_comp_smul (f := f) (x := z) (-1:ℝ)
  rw [he, neg_one_smul, neg_one_smul] at hd
  unfold gradient
  rw [hd, map_neg, neg_neg]

theorem field_odd (z : E) : field (-z) = -field z := by
  simp only [field, Pi.add_apply, Pi.neg_apply, per_W_odd, gradient_odd T_even]
  abel

theorem field_smooth (x : E) (hx : proj x ≠ 0) : ContDiffAt ℝ ∞ field x :=
  (per_W_smooth x hx).add (gradient_smooth T_smooth).neg.contDiffAt

theorem field_gradient (x : E) (hx : proj x ≠ 0) :
    ContDiffAt ℝ ∞ potential x ∧ field x = -gradient potential x := by
  have hu := per_U_smooth x hx
  refine ⟨hu.add T_smooth.contDiffAt, ?_⟩
  rw [field, Pi.add_apply, Pi.neg_apply, per_gradient x hx, potential]
  unfold gradient
  rw [fderiv_add (hu.differentiableAt (by simp)) (T_smooth.differentiable (by simp) x), map_add]
  abel

theorem field_split : ∃ K₁ : Field, ContDiffAt ℝ ∞ K₁ 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:E), field z = K₀ z + K₁ z := by
  refine ⟨-gradient T, (gradient_smooth T_smooth).neg.contDiffAt, ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ball_mem_nhds (0:E) (show (0:ℝ) < 1/8 by norm_num)] with z hz
  have h := mem_ball_zero_iff.mp hz
  rw [field, Pi.add_apply, (per_small W (show ‖z‖ < 1/2 by linarith)).eq_of_nhds,
    W_inside h]

theorem field_bounds : KernelBounds field :=
  kernelBounds_of_split field_periodic field_odd field_smooth field_split

end ColdSheet.Three.Kernel
