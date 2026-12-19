/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Calculus

/-! The force is the absolutely integrated sum of its dyadic shells. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace ColdSheet.Three.Scale
open Density Geometry

private lemma dyadic_summable : Summable scale := by
  unfold scale
  simpa only [one_div] using summable_geometric_two

private lemma tail_zero_eventually (x : E) : ∀ᶠ k in atTop, tail k x = 0 := by
  rcases eq_or_lt_of_le (td_nonneg x 0) with hx | hx
  · have hz : Kernel.center (proj x) = 0 :=
      norm_eq_zero.mp ((Kernel.center_norm x).trans hx.symm)
    exact Eventually.of_forall fun k => by
      rw [tail, Kernel.per, rescale, hz, smul_zero, Kernel.W, smul_zero, smul_zero]
  · filter_upwards [dyadic_summable.tendsto_atTop_zero.eventually (gt_mem_nhds hx)] with k hk
    exact rescale_vanish (fun _ => Kernel.W_outside) 2 k x hk

private lemma shell_tsum (x : E) : (∑' k, shell k x) = Kernel.per Kernel.W x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tail_zero_eventually x)
  have hs : HasSum (fun k => shell k x) (∑ k ∈ Finset.range N, shell k x) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have hle := le_of_not_gt (mt Finset.mem_range.mpr hk)
    rw [shell_eq, hN k hle, hN (k+1) (Nat.le_succ_of_le hle), sub_zero]
  rw [hs.tsum_eq]
  simp_rw [shell_eq]
  rw [Finset.sum_range_sub' (fun k => tail k x), hN N le_rfl, sub_zero]
  simp only [tail, Kernel.per, rescale, scale, pow_zero, inv_one, one_pow, one_smul]

variable {Y : Field} {l M : ℝ} {n : ℕ}

private lemma shell_int (h : Model Y l M n) (q : E) (k : ℕ) :
    Integrable (fun u => shell k (Y q - Y u)) dq :=
  integrable_dq_cont ((shell_smooth k).continuous.comp (continuous_const.sub h.smooth.continuous))

private lemma shell_summable (h : Model Y l M n) (q : E) :
    Summable (fun k => ∫ u, ‖shell k (Y q - Y u)‖ ∂dq) := by
  obtain ⟨C, hC⟩ := (Kernel.compact_ball shape_out).exists_bound_of_continuous
    shape_smooth.continuous
  have hc := (norm_nonneg _).trans (hC 0)
  refine .of_norm_bounded (dyadic_summable.mul_left (8*C/l)) fun k => ?_
  have hp := scale_pos k
  refine ((h.sparse k q).bound (f := fun u => ‖shell k (Y q - Y u)‖)
    (div_nonneg hc (pow_nonneg hp.le 2)) ?_).trans ?_
  · intro u hu
    refine ⟨?_, ?_⟩
    · by_contra hh
      apply hu
      rw [(shell_vanish hh).1, norm_zero]
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact rescale_norm hC 2 k _
  · have hl := h.pos
    field_simp
    exact le_rfl

lemma per_integrable (h : Model Y l M n) (q : E) :
    Integrable (fun u => Kernel.per Kernel.W (Y q - Y u)) dq := by
  have hi := shell_int h q
  have hs := shell_summable h q
  simp_rw [← shell_tsum]
  refine ⟨(AEMeasurable.tsum (fun k => (hi k).aemeasurable)).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (g := fun u => ∑' k, ‖shell k (Y q - Y u)‖ₑ)
    (fun _ => enorm_tsum_le_tsum_enorm)) ?_
  rw [lintegral_tsum (fun k => (hi k).1.enorm)]
  refine lt_of_eq_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' k, ∫ u, ‖shell k (Y q - Y u)‖ ∂dq))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (fun _ => norm_nonneg _)) hs]
  exact tsum_congr fun k => (ofReal_integral_norm_eq_lintegral_enorm (hi k)).symm

theorem shell_hasSum (h : Model Y l M n) (q : E) :
    HasSum (fun k => F (shell k) Y q) (F (Kernel.per Kernel.W) Y q) := by
  have hs := hasSum_integral_of_summable_integral_norm (shell_int h q) (shell_summable h q)
  simp_rw [shell_tsum] at hs
  exact hs

end ColdSheet.Three.Scale
