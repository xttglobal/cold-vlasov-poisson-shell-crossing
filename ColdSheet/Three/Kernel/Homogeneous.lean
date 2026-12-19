/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Average
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The Newtonian singularity and all its regularisations obey a single
scaling law. The constants come from one compact set of normalised parameters. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

theorem smooth_K₀ {z : E} (hz : z ≠ 0) : ContDiffAt ℝ ∞ K₀ z := by
  have h : 4 * Real.pi * ‖z‖ ^ 3 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz))
  exact (((contDiffAt_const.mul ((contDiffAt_norm ℝ hz).pow 3)).inv h).neg).smul contDiffAt_id

theorem norm_K₀ {z : E} (hz : z ≠ 0) : ‖K₀ z‖ = (4 * Real.pi)⁻¹ * ‖z‖ ^ (-(2 : ℝ)) := by
  have h : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [K₀, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mul_pos (by positivity) (pow_pos h 3))),
    Real.rpow_neg h.le, Real.rpow_two, pow_succ]
  simp only [mul_inv, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

theorem local_K₀ : LocallyIntegrable K₀ := by
  apply locallyIntegrable_of_norm_le_rpow (by simp) (α := 2) (C := (4 * Real.pi)⁻¹) (by norm_num)
  · have hn : ∀ᵐ z : E, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with z hz using (norm_K₀ hz).le
  · unfold K₀
    exact (by fun_prop : Measurable (fun z : E => (-(4 * Real.pi * ‖z‖ ^ 3)⁻¹) • z)).aestronglyMeasurable

theorem scale_K₀ {r : ℝ} (hr : 0 < r) (z : E) : K₀ (r • z) = (r ^ 2)⁻¹ • K₀ z := by
  rw [K₀, K₀, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, smul_smul, mul_pow]
  congr 1
  rw [mul_inv, mul_inv, neg_mul, mul_neg]
  congr 1
  rw [show r ^ 3 = r ^ 2 * r from pow_succ r 2, mul_inv]
  calc
    _ = (4 * Real.pi)⁻¹ * (r ^ 2)⁻¹ * (‖z‖ ^ 3)⁻¹ * (r⁻¹ * r) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hr.ne', mul_one, mul_inv]; ring

theorem compact_bound {f : ℝ → Field} (j : ℕ) {S : Set (ℝ × E)} (hc : IsCompact S)
    (h : ∀ p ∈ S, ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C := by
  have hcont : ContinuousOn (fun p : ℝ × E => ‖iteratedFDeriv ℝ j (f p.1) p.2‖) S :=
    fun p hp => (continuousAt_partial_norm j (h p hp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hc.image_of_continuousOn hcont).bddAbove
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun p hp => (hC (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

theorem scaled_deriv (f : Field) {r : ℝ} (hr : 0 < r) (x : E) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => f (r • z)) x = r ^ j • iteratedFDeriv ℝ j f (r • x) := by
  let e : E ≃L[ℝ] E := (Units.mk0 r hr.ne') • ContinuousLinearEquiv.refl ℝ E
  have he : iteratedFDeriv ℝ j (f ∘ e) x =
      (iteratedFDeriv ℝ j f (e x)).compContinuousLinearMap (fun _ => e.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using
      e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) j
  change iteratedFDeriv ℝ j (f ∘ e) x = r ^ j • iteratedFDeriv ℝ j f (e x)
  rw [he]
  ext1 v
  change iteratedFDeriv ℝ j f (e x) (fun i => r • v i) =
    r ^ j • iteratedFDeriv ℝ j f (e x) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (e x)).map_smul_univ (fun _ => r) v

theorem homogeneous_deriv {f : ℝ → Field}
    (h : ∀ r : ℝ, 0 < r → ∀ s : ℝ, ∀ x : E, f (r*s) (r • x) = (r^2)⁻¹ • f s x)
    {r : ℝ} (hr : 0 < r) {s : ℝ} {x : E} (hc : ContDiffAt ℝ ∞ (f s) x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f (r*s)) (r • x)‖ * r ^ (2+j) = ‖iteratedFDeriv ℝ j (f s) x‖ := by
  have hg := scaled_deriv (f (r*s)) hr x j
  simp_rw [h r hr] at hg
  rw [iteratedFDeriv_const_smul_apply' (i := j) (contDiffAt_infty.mp hc j)] at hg
  have he := congrArg norm hg
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr j),
    abs_of_pos (inv_pos.mpr (pow_pos hr 2))] at he
  rw [pow_add, mul_comm, mul_assoc, ← he, mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')]

def shell : Set (ℝ × E) := {p | 0 ≤ p.1 ∧ p.1 + ‖p.2‖ = 1}

theorem shell_compact : IsCompact shell := by
  have hclosed : IsClosed shell :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq (continuous_fst.add continuous_snd.norm) continuous_const)
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : E) 1)).of_isClosed_subset
      hclosed ?_
  rintro ⟨s,x⟩ ⟨hs,hx⟩
  change s + ‖x‖ = 1 at hx
  exact ⟨⟨hs, (le_add_of_nonneg_right (norm_nonneg _)).trans_eq hx⟩,
    mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_left hs).trans_eq hx)⟩

theorem homogeneous_bound {f : ℝ → Field}
    (h : ∀ r : ℝ, 0 < r → ∀ s : ℝ, ∀ x : E, f (r*s) (r • x) = (r^2)⁻¹ • f s x)
    (hc : ∀ p ∈ shell, ContDiffAt ℝ ∞ (Function.uncurry f) p) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → ∀ x : E, 0 < s + ‖x‖ →
      ‖iteratedFDeriv ℝ j (f s) x‖ * (s + ‖x‖) ^ (2+j) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := compact_bound j shell_compact hc
  refine ⟨C,hC,?_⟩
  intro s hs x hr
  let r := s + ‖x‖
  let p := (r⁻¹ * s, r⁻¹ • x)
  have hp : p ∈ shell := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) hs, ?_⟩
    dsimp only [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← mul_add]
    exact inv_mul_cancel₀ hr.ne'
  have hd : ContDiffAt ℝ ∞ (f p.1) p.2 :=
    (hc p hp).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have he := homogeneous_deriv h hr hd j
  dsimp only [p, r] at he
  rw [mul_inv_cancel_left₀ hr.ne', smul_inv_smul₀ hr.ne'] at he
  exact he.le.trans (hbound p hp)

end ColdSheet.Three.Kernel
