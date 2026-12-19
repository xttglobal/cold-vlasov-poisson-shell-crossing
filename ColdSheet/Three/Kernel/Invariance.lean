/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Series

/-! The transfer divided by four averages the inverse branches. It contracts
the Lipschitz constant, so the smooth fixed points are constant. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

theorem transfer_add (f g : Potential) (x : E) :
    transfer (f + g) x = transfer f x + transfer g x := by
  simp only [transfer, Pi.add_apply, Finset.sum_add_distrib, smul_add]

theorem transfer_even {f : Potential} (hp : Periodic3 f) (he : ∀ x, f (-x) = f x)
    (x : E) : transfer f (-x) = transfer f x := by
  unfold transfer
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hp _ _ (half_even i x)).trans (he _)

theorem correction_even {f : Potential} (hp : Periodic3 f) (he : ∀ x, f (-x) = f x)
    (x : E) : correction f (-x) = correction f x := by
  have h (n : ℕ) : ∀ y, levels f n (-y) = levels f n y := by
    induction n with
    | zero => exact fun y => congrArg (· - f 0) (he y)
    | succ n ih =>
      exact fun y => congrArg (· - transfer (levels f n) 0)
        (transfer_even (periodic_levels hp n) ih y)
  exact tsum_congr (fun n => h n x)

theorem constant_of_invariant {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ x, f x = (4 : ℝ)⁻¹ * transfer f x) (x : E) : f x = f 0 := by
  obtain ⟨M,hM⟩ := hp.derivative.bounded (hf.continuous_fderiv (by simp))
  have hb (n : ℕ) (z w : E) : ‖f z - f w‖ ≤ M * ((2:ℝ)⁻¹)^n * ‖z-w‖ := by
    induction n generalizing z w with
    | zero =>
      rw [pow_zero, mul_one]
      exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hf.differentiable (by simp) z) (fun z _ => hM z) (mem_univ w) (mem_univ z)
    | succ n ih =>
      rw [hi z, hi w, ← mul_sub, transfer, transfer, ← smul_sub, ← Finset.sum_sub_distrib,
        norm_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 4⁻¹), abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
      have hsum : ‖∑ i : Bits, (f (half i z) - f (half i w))‖ ≤
          ∑ _ : Bits, M * ((2:ℝ)⁻¹)^n * ((2:ℝ)⁻¹ * ‖z-w‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (ih _ _).trans_eq ?_
        rw [half, half, ← smul_sub, add_sub_add_right_eq_sub, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
        (by norm_num : (0:ℝ) ≤ 2⁻¹)) (by norm_num : (0:ℝ) ≤ 4⁻¹)).trans_eq ?_
      norm_num [Bits, Fintype.card_fun, pow_succ]
      ring
  have ht := (geometric_decay M).tendsto_atTop_zero.mul_const ‖x-(0:E)‖
  rw [zero_mul] at ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall
    (fun n => hb n x 0))))

theorem fixed_off_pole {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    (hi : ∀ x, proj x ≠ 0 → f x = (4 : ℝ)⁻¹ * transfer f x) (x : E) : f x = f 0 := by
  refine constant_of_invariant hp hf ?_ x
  intro z
  by_cases hz : proj z = 0
  · have hn : ∀ᶠ y in 𝓝[≠] (0:E), proj y ≠ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds centered_nhds, self_mem_nhdsWithin] with y hy h
      exact fun he => h (eq_zero_centered hy he)
    have hu := (hf.continuous.continuousWithinAt (x := 0) (s := {(0:E)}ᶜ)).tendsto
    have hv := ((continuous_const (y := (4:ℝ)⁻¹)).mul
      (smooth_transfer hf).continuous).continuousWithinAt (x := 0) (s := {(0:E)}ᶜ)
    rw [hp z 0 (hz.trans proj_zero.symm), periodic_transfer hp z 0 (hz.trans proj_zero.symm)]
    exact tendsto_nhds_unique hu (hv.tendsto.congr' (hn.mono fun y hy => (hi y hy).symm))
  exact hi z hz

end ColdSheet.Three.Kernel
