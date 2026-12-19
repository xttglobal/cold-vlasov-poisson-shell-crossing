/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Support
import ColdSheet.Three.Kernel.Repair

/-! The pole cancels exactly in the doubling defect. Every other inverse
branch is regular there. -/
noncomputable section
open MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

theorem smooth_translate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → V} (hp : Periodic3 f) {x y : E} (he : proj y = proj x)
    (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ f x := by
  have h : ContDiffAt ℝ ∞ (fun z => f (z+(y-x))) x :=
    ContDiffAt.comp (f := fun z : E => z+(y-x)) x
      (show ContDiffAt ℝ ∞ f (x+(y-x)) by rwa [show x+(y-x) = y by abel])
      (contDiffAt_id.add contDiffAt_const)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z =>
    hp _ _ (by rw [proj_add, proj_sub, he, sub_self, add_zero]))

theorem per_smooth_off {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    (hf : ∀ x, 1/4 < ‖x‖ → f x = 0) (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (x : E) (hx : proj x ≠ 0) : ContDiffAt ℝ ∞ (per f) x := by
  obtain ⟨y,hy,he⟩ := centered_rep x
  have hn : y ≠ 0 := fun h => hx (by rw [← he, h, proj_zero])
  exact smooth_translate (periodic_per f) he
    ((hd y hn).congr_of_eventuallyEq (per_centered hf hy))

theorem per_U_smooth (x : E) (hx : proj x ≠ 0) : ContDiffAt ℝ ∞ (per U) x :=
  per_smooth_off (fun _ => U_outside) (fun _ => U_smooth) x hx

theorem per_W_smooth (x : E) (hx : proj x ≠ 0) : ContDiffAt ℝ ∞ (per W) x :=
  per_smooth_off (fun _ => W_outside) (fun _ => W_smooth) x hx

theorem per_R_smooth : ContDiff ℝ ∞ (per R) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨y,hy,he⟩ := centered_rep x
  exact smooth_translate (periodic_per R) he
    (R_smooth.contDiffAt.congr_of_eventuallyEq (per_centered (fun _ => R_outside) hy))

theorem per_lap (x : E) (hx : proj x ≠ 0) : laplacian (per U) x = per R x := by
  obtain ⟨y,hy,he⟩ := centered_rep x
  have hn : y ≠ 0 := fun h => hx (by rw [← he, h, proj_zero])
  rw [← lap_periodic (periodic_per U) y x he, ← periodic_per R y x he,
    (laplacian_congr_nhds (per_centered (fun _ => U_outside) hy)).eq_of_nhds,
    (per_centered (fun _ => R_outside) hy).eq_of_nhds, U_laplacian hn]

theorem per_gradient (x : E) (hx : proj x ≠ 0) : per W x = -gradient (per U) x := by
  obtain ⟨y,hy,he⟩ := centered_rep x
  have hn : y ≠ 0 := fun h => hx (by rw [← he, h, proj_zero])
  rw [← gradient_periodic (periodic_per U) y x he, ← periodic_per W y x he,
    (per_centered (fun _ => W_outside) hy).eq_of_nhds, W_gradient hn]
  unfold gradient
  rw [(per_centered (fun _ => U_outside) hy).fderiv_eq]

theorem proj_neg (x : E) : proj (-x) = -proj x := by
  rw [← zero_sub, proj_sub, proj_zero, zero_sub]

theorem centered_neg {x : E} (hx : x ∈ centered) : -x ∈ centered := by
  change td (-x) 0 = ‖-x‖
  rw [norm_neg, ← show td x 0 = ‖x‖ from hx]
  simp only [td, torusDist, proj_neg, proj_zero, Pi.neg_apply, Pi.zero_apply, dist_zero_right,
    norm_neg]

theorem per_U_even (x : E) : per U (-x) = per U x := by
  obtain ⟨y,hy,he⟩ := centered_rep x
  rw [← periodic_per U y x he, ← periodic_per U (-y) (-x) (by rw [proj_neg, proj_neg, he]),
    (per_centered (fun _ => U_outside) hy).eq_of_nhds,
    (per_centered (fun _ => U_outside) (centered_neg hy)).eq_of_nhds, U_even]

theorem per_W_odd (x : E) : per W (-x) = -per W x := by
  obtain ⟨y,hy,he⟩ := centered_rep x
  rw [← periodic_per W y x he, ← periodic_per W (-y) (-x) (by rw [proj_neg, proj_neg, he]),
    (per_centered (fun _ => W_outside) hy).eq_of_nhds,
    (per_centered (fun _ => W_outside) (centered_neg hy)).eq_of_nhds, W_odd]

theorem half_origin {i : Bits} (hi : i ≠ 0) : proj (half i 0) ≠ 0 := by
  intro h
  apply hi
  funext j
  have h0 := congrFun h j
  change (((2:ℝ)⁻¹ * (((0 : E) + corner i) j)) : UnitAddCircle) = 0 at h0
  rw [zero_add] at h0
  change (((2:ℝ)⁻¹ * ((i j).val : ℝ)) : UnitAddCircle) = 0 at h0
  change i j = 0
  generalize i j = k at *
  fin_cases k
  · rfl
  · have hh := AddCircle.norm_half_period_eq (1:ℝ)
    change (((2:ℝ)⁻¹ * ((1 : ℕ) : ℝ)) : UnitAddCircle) = 0 at h0
    rw [Nat.cast_one, mul_one, ← one_div] at h0
    rw [h0, norm_zero] at hh
    norm_num at hh

theorem half_zero (z : E) : half 0 z = (2:ℝ)⁻¹ • z := by
  have h : corner 0 = 0 := by ext; simp [corner]
  rw [half, h, add_zero]

theorem cancel_near {z : E} (hz : ‖z‖ < 1/8) : per U (half 0 z) = 2 * per U z := by
  have hn : ‖half 0 z‖ = (2:ℝ)⁻¹ * ‖z‖ := by
    rw [half_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  have h : ‖half 0 z‖ < 1/8 := by rw [hn]; linarith
  rw [(per_small U (show ‖half 0 z‖ < 1/2 by linarith)).eq_of_nhds,
    (per_small U (show ‖z‖ < 1/2 by linarith)).eq_of_nhds, U_inside h, U_inside hz, hn,
    div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
  ring

theorem defect_smooth_zero : ContDiffAt ℝ ∞ (defect (per U)) 0 := by
  let S := Finset.univ.erase (0:Bits)
  have hc : ContDiffAt ℝ ∞ (fun x => ∑ i ∈ S, per U (half i x)) 0 := by
    refine ContDiffAt.sum fun i hi => ?_
    exact (per_U_smooth _ (half_origin (Finset.mem_erase.mp hi).1)).comp 0
      (half_smooth i).contDiffAt
  refine ((contDiffAt_const (c := (2:ℝ)⁻¹)).smul hc).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0:E) (show (0:ℝ) < 1/8 by norm_num)] with z hz
  rw [defect, Pi.sub_apply, transfer, ← Finset.add_sum_erase Finset.univ
    (fun i => per U (half i z)) (Finset.mem_univ (0:Bits)), cancel_near (mem_ball_zero_iff.mp hz)]
  simp only [S, Pi.mul_apply, smul_eq_mul]
  ring

theorem defect_smooth : ContDiff ℝ ∞ (defect (per U)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : proj x = 0
  · exact smooth_translate (periodic_defect (periodic_per U)) (proj_zero.trans hx.symm)
      defect_smooth_zero
  exact (smooth_transfer_at (fun i => per_U_smooth _ (half_nonzero hx i))).sub
    (per_U_smooth x hx)

def S : Potential := correction (defect (per U))

theorem S_smooth : ContDiff ℝ ∞ S :=
  correction_smooth (periodic_defect (periodic_per U)) defect_smooth

theorem S_periodic : Periodic3 S := correction_periodic (periodic_defect (periodic_per U))

theorem S_even (x : E) : S (-x) = S x := by
  refine correction_even (periodic_defect (periodic_per U)) (fun z => ?_) x
  rw [defect, Pi.sub_apply, Pi.sub_apply, per_U_even, transfer_even (periodic_per U) per_U_even]

theorem S_lap (x : E) : per R x + laplacian S x = -1 :=
  repair (periodic_per U) per_U_smooth per_lap defect_smooth (periodic_per R)
    per_R_smooth per_R_mass x

end ColdSheet.Three.Kernel
