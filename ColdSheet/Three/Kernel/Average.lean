/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Base
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Joint regularity of compact averages. Differentiating with respect to scale as
well as position lets us use compactness to estimate all spatial derivatives. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution
namespace ColdSheet.Three.Kernel

theorem volume_neg : (volume : Measure E).IsNegInvariant := by
  constructor
  simpa [Measure.neg_def, finrank_euclideanSpace_fin] using
    Measure.map_addHaar_smul (volume : Measure E) (r := (-1 : ℝ)) (by norm_num)

attribute [local instance] volume_neg

def avg (K : Field) (χ : Potential) (s : ℝ) (x : E) : E := ∫ z, χ z • K (x - s • z)

theorem avg_zero {χ : Potential} (hχ : Mollifier χ) (K : Field) : avg K χ 0 = K := by
  funext x
  simp only [avg, zero_smul, sub_zero, integral_smul_const, hχ.2.2.2.2, one_smul]

theorem avg_pos {s : ℝ} (hs : 0 < s) (K : Field) (χ : Potential) :
    softened K χ s = avg K χ s := by
  rw [softened, if_neg hs.ne']
  rfl

def scaled (χ : Potential) (s : ℝ) (z : E) := (s ^ 3)⁻¹ * χ (s⁻¹ • z)

theorem avg_eq {s : ℝ} (hs : 0 < s) (K : Field) (χ : Potential) (x : E) :
    avg K χ s x = (scaled χ s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K) x := by
  rw [convolution_lsmul]
  have h := Measure.integral_comp_smul_of_nonneg volume
      (fun z : E => χ (s⁻¹ • z) • K (x - z)) s (hR := hs.le)
  simpa only [avg, scaled, inv_smul_smul₀ hs.ne', finrank_euclideanSpace_fin, mul_smul,
    integral_smul] using h

theorem scaled_support {s R : ℝ} (hs : 0 < s) (hR : s < R) {χ : Potential}
    (hχ : Mollifier χ) {z : E} (hz : z ∉ closedBall (0 : E) R) : scaled χ s z = 0 := by
  rw [scaled, hχ.2.2.2.1, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), one_lt_inv_mul₀ hs]
  exact hR.trans (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz))

theorem scaled_smooth {χ : Potential} (hχ : Mollifier χ) {s : ℝ} (hs : 0 < s) (z : E) :
    ContDiffAt ℝ ∞ (Function.uncurry (scaled χ)) (s,z) := by
  have h : ContDiffAt ℝ ∞ (@Prod.fst ℝ E) (s,z) := contDiffAt_fst
  exact ((h.pow 3).inv (pow_ne_zero _ hs.ne')).mul
    (hχ.1.contDiffAt.comp _ ((h.inv hs.ne').smul contDiffAt_snd))

theorem avg_smooth_pos {K : Field} (hK : LocallyIntegrable K) {χ : Potential}
    (hχ : Mollifier χ) {s : ℝ} (hs : 0 < s) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry (avg K χ)) (s,x) := by
  let S := Ioo (0 : ℝ) (s+1)
  have hS : IsOpen S := isOpen_Ioo
  have hg : ContDiffOn ℝ ∞ (Function.uncurry (scaled χ)) (S ×ˢ univ) := by
    rintro ⟨r, y⟩ hy
    exact (scaled_smooth hχ hy.1.1 y).contDiffWithinAt
  have h := contDiffOn_convolution_left_with_param (ContinuousLinearMap.lsmul ℝ ℝ)
    hS (isCompact_closedBall (0 : E) (s+1))
    (fun _ _ hr hz => scaled_support hr.1 hr.2 hχ hz) hK hg
  have hm : S ×ˢ (univ : Set E) ∈ 𝓝 (s,x) :=
    (hS.prod isOpen_univ).mem_nhds ⟨⟨hs, lt_add_one s⟩, mem_univ _⟩
  refine (h.contDiffAt hm).congr_of_eventuallyEq ?_
  filter_upwards [hm] with q hq using avg_eq hq.1.1 K χ q.2

/-- At zero scale, use integration of a smooth compactly supported family,
expressed as convolution against the constant function one. -/
theorem avg_smooth_zero {K : Field} {x : E}
    (hK : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ K z) {χ : Potential} (hχ : Mollifier χ) :
    ContDiffAt ℝ ∞ (Function.uncurry (avg K χ)) (0,x) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hK
  let S : Set (ℝ × E) := {p | ‖p.2 - x‖ + |p.1| * 2 < r}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hm : S ∈ 𝓝 (0,x) := hS.mem_nhds (by simpa [S] using hr)
  let g : (ℝ × E) → E → E := fun p z => χ z • K (p.2 - p.1 • z)
  have hsup : ∀ p z, p ∈ S → z ∉ closedBall (0 : E) 1 → g p z = 0 := by
    intro p z _ hz
    dsimp only [g]
    rw [hχ.2.2.2.1 z (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)),
      zero_smul]
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (S ×ˢ univ) := by
    rintro ⟨p,z⟩ hp
    apply ContDiffAt.contDiffWithinAt
    by_cases hz : 1 < ‖z‖
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.norm.continuousAt.eventually
        (lt_mem_nhds hz))] with q hq
      change χ q.2 • K (q.1.2 - q.1.1 • q.2) = (0 : E)
      rw [hχ.2.2.2.1 q.2 hq, zero_smul]
    · have hb : dist (p.2 - p.1 • z) x < r := by
        rw [dist_eq_norm, sub_right_comm]
        refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ hp.1)
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((le_of_not_gt hz).trans one_le_two) (abs_nonneg _))
      have hmap : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × E => q.1.2 - q.1.1 • q.2) (p,z) := by
        fun_prop
      exact (hχ.1.contDiffAt.comp _ contDiffAt_snd).smul ((hball hb).comp
        (f := fun q : (ℝ × E) × E => q.1.2 - q.1.1 • q.2) (p,z) hmap)
  have h := contDiffOn_convolution_left_with_param_comp
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip)
    (v := fun _ : ℝ × E => (0 : E)) contDiffOn_const hS
    (isCompact_closedBall (0 : E) 1) hsup
    (locallyIntegrable_const (μ := (volume : Measure E)) (1 : ℝ)) hg
  refine (h.contDiffAt hm).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro p
  simp only [convolution_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, one_smul]
  rfl

/-- Iterating the ordinary parametric derivative gives continuity of its norm. -/
theorem continuousAt_partial_norm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : ℕ) {f : ℝ → E → V} {p : ℝ × E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) p) :
    ContinuousAt (fun q : ℝ × E => ‖iteratedFDeriv ℝ j (f q.1) q.2‖) p := by
  induction j generalizing V with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero] using
      (show ContinuousAt (fun q : ℝ × E => ‖f q.1 q.2‖) p from h.continuousAt.norm)
  | succ j ih =>
    have hc : ContDiffAt ℝ ∞
        (Function.uncurry (fun s => fderiv ℝ (f s))) p := by
      have hu : ContDiffAt ℝ ∞ (fun q : (ℝ × E) × E => f q.1.1 q.2) (p,p.2) :=
        h.comp (f := fun q : (ℝ × E) × E => (q.1.1,q.2)) (p,p.2) (by fun_prop)
      exact ContDiffAt.fderiv (f := fun q : ℝ × E => f q.1) hu contDiffAt_snd (by simp)
    simpa only [norm_iteratedFDeriv_fderiv] using ih hc

end ColdSheet.Three.Kernel
