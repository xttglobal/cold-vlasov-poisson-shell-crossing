/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Invariance
import ColdSheet.Three.Kernel.Calculus

/-! A parametrix with a smooth doubling defect has a smooth periodic repair.
Commuting the Laplacian through doubling forces the remaining error to be
constant, which the mean then determines. -/
noncomputable section
open MeasureTheory Set Filter InnerProductSpace Laplacian
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

theorem transfer_lap {f : Potential} {x : E}
    (hf : ∀ i, ContDiffAt ℝ ∞ f (half i x)) :
    laplacian (transfer f) x = (4 : ℝ)⁻¹ * transfer (laplacian f) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ frame,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ frame]
  simp only [transfer_deriv 2 hf]
  simp only [transfer, smul_apply, sum_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem lap_correction {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) (x : E) :
    laplacian (correction f) x = laplacian f x +
      (4 : ℝ)⁻¹ * transfer (laplacian (correction f)) x := by
  have hs := correction_smooth hp hf
  have ht := smooth_transfer hs
  have eq : correction f = (fun z => f z - f 0) +
      (fun z => transfer (correction f) z - transfer (correction f) 0) :=
    funext (correction_eq hp hf)
  have h₁ : ContDiffAt ℝ 2 (fun z => f z - f 0) x :=
    (contDiffAt_infty.mp hf.contDiffAt 2).sub contDiffAt_const
  have h₂ : ContDiffAt ℝ 2 (fun z => transfer (correction f) z - transfer (correction f) 0) x :=
    (contDiffAt_infty.mp ht.contDiffAt 2).sub contDiffAt_const
  conv_lhs => rw [eq]
  rw [h₁.laplacian_add h₂, lap_const_sub hf, lap_const_sub ht,
    transfer_lap (fun i => hs.contDiffAt)]

def defect (f : Potential) : Potential := transfer f - f

theorem periodic_defect {f : Potential} (hp : Periodic3 f) : Periodic3 (defect f) :=
  fun x y he => by rw [defect, Pi.sub_apply, Pi.sub_apply, hp x y he, periodic_transfer hp x y he]

theorem smooth_transfer_at {f : Potential} {x : E}
    (hf : ∀ i, ContDiffAt ℝ ∞ f (half i x)) : ContDiffAt ℝ ∞ (transfer f) x :=
  (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul
    (ContDiffAt.sum (s := Finset.univ) (f := fun i z => f (half i z))
      (fun i _ => (hf i).comp x (half_smooth i).contDiffAt))

theorem lap_defect {f r : Potential} (hf : ∀ x, proj x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hr : ∀ x, proj x ≠ 0 → laplacian f x = r x) {x : E} (hx : proj x ≠ 0) :
    laplacian (defect f) x = (4 : ℝ)⁻¹ * transfer r x - r x := by
  have ha (i : Bits) := hf _ (half_nonzero hx i)
  rw [defect, (contDiffAt_infty.mp (smooth_transfer_at ha) 2).laplacian_sub
    (contDiffAt_infty.mp (hf x hx) 2), hr x hx, transfer_lap ha]
  have he : transfer (laplacian f) x = transfer r x := by
    unfold transfer
    congr 1
    exact Finset.sum_congr rfl fun i _ => hr _ (half_nonzero hx i)
  rw [he]

theorem repair {f r : Potential} (hp : Periodic3 f)
    (hf : ∀ x, proj x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hr : ∀ x, proj x ≠ 0 → laplacian f x = r x)
    (hd : ContDiff ℝ ∞ (defect f)) (hrp : Periodic3 r) (hrs : ContDiff ℝ ∞ r)
    (hrm : (∫ x, r x ∂dq) = -1) (x : E) :
    r x + laplacian (correction (defect f)) x = -1 := by
  let s := correction (defect f)
  let q := r + laplacian s
  have hc : ContDiff ℝ ∞ s := correction_smooth (periodic_defect hp) hd
  have hs : Periodic3 s := correction_periodic (periodic_defect hp)
  have qp : Periodic3 q := fun x y he => by
    rw [show q = r + laplacian s from rfl, Pi.add_apply, Pi.add_apply, hrp x y he,
      lap_periodic hs x y he]
  have qc : ContDiff ℝ ∞ q := hrs.add (lap_smooth hc)
  have hi (z : E) (hz : proj z ≠ 0) : q z = (4 : ℝ)⁻¹ * transfer q z := by
    dsimp only [q, Pi.add_apply]
    rw [transfer_add]
    unfold s
    rw [lap_correction (periodic_defect hp) hd, lap_defect hf hr hz]
    ring
  have he : q = (fun _ => q 0) := funext (fixed_off_pole qp qc hi)
  have hm : (∫ z, q z ∂dq) = -1 := by
    change (∫ z, r z + laplacian s z ∂dq) = -1
    rw [integral_add (integrable_dq_cont hrs.continuous)
      (integrable_dq_cont (lap_smooth hc).continuous), hrm, lap_mean hs hc, add_zero]
  conv_lhs at hm => rw [he]
  change q x = -1
  rw [fixed_off_pole qp qc hi]
  simpa using hm

end ColdSheet.Three.Kernel
