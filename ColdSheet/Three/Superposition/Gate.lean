/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Cost
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Time cutoffs for subsolutions, with the boundary mass exactly one. -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped Topology ContDiff
namespace ColdSheet.Three.Weak.SP

def ramp (a d s : ℝ) := smoothTransition ((s-a)/d)
def gate (T d s : ℝ) := ramp d d s - ramp (T-2*d) d s

variable {a d T t : ℝ}

lemma ramp_smooth (a d : ℝ) : ContDiff ℝ ∞ (ramp a d) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)

lemma gate_smooth (T d : ℝ) : ContDiff ℝ ∞ (gate T d) :=
  (ramp_smooth d d).sub (ramp_smooth (T-2*d) d)

lemma ramp_zero (hd : 0 < d) (ht : t ≤ a) : ramp a d t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)

lemma ramp_one (hd : 0 < d) (ht : a+d ≤ t) : ramp a d t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith only [ht]))

lemma deriv_ramp_nonneg (a t : ℝ) (hd : 0 < d) : 0 ≤ deriv (ramp a d) t := by
  have h : Monotone (ramp a d) := fun _ _ h =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le)
  exact h.deriv_nonneg

lemma deriv_ramp_support (hd : 0 < d) (h : deriv (ramp a d) t ≠ 0) :
    t ∈ Icc a (a+d) := by
  constructor
  · by_contra! ht
    have he : ramp a d =ᶠ[𝓝 t] fun _ => (0:ℝ) :=
      (gt_mem_nhds ht : ∀ᶠ s in 𝓝 t, s < a).mono fun _ hs => ramp_zero hd hs.le
    exact h (by rw [he.deriv_eq,deriv_const])
  · by_contra! ht
    have he : ramp a d =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
      (lt_mem_nhds ht : ∀ᶠ s in 𝓝 t, a+d < s).mono fun _ hs => ramp_one hd hs.le
    exact h (by rw [he.deriv_eq,deriv_const])

lemma deriv_ramp_cont (a d : ℝ) : Continuous (deriv (ramp a d)) :=
  (ramp_smooth a d).continuous_deriv (by simp)

lemma deriv_ramp_mass (hd : 0 < d) (ha : 0 ≤ a) (ha' : a+d ≤ T) :
    (∫ s in Icc 0 T, deriv (ramp a d) s) = 1 := by
  have hT : 0 ≤ T := by linarith
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (ramp_smooth a d).differentiable (by simp) t)
      ((deriv_ramp_cont a d).intervalIntegrable _ _),
    ramp_one hd ha',ramp_zero hd ha,sub_zero]

lemma gate_mem (hd : 0 < d) (hT : 4*d ≤ T) (t : ℝ) : gate T d t ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith only [hd,hT]) hd.le)),?_⟩
  exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)

lemma gate_support (hd : 0 < d) (hT : 4*d ≤ T) (h : gate T d t ≠ 0) :
    t ∈ Icc d (T-d) := by
  constructor
  · by_contra! ht
    exact h (by rw [gate,ramp_zero hd ht.le,ramp_zero hd (by linarith),sub_self])
  · by_contra! ht
    exact h (by rw [gate,ramp_one hd (by linarith),ramp_one hd (by linarith),sub_self])

lemma gate_limit (ht : t ∈ Ioo 0 T) :
    Tendsto (fun d : ℝ => gate T d t) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT (half_pos ht.1),Ioc_mem_nhdsGT (half_pos (sub_pos.mpr ht.2))]
    with d hd hd'
  rw [gate,ramp_one hd.1 (by linarith [hd.2]),ramp_zero hd.1 (by linarith [hd'.2]),sub_zero]

def probe (T d : ℝ) (g : Z → ℝ) (z : Z) := gate T d z.1 * g z

lemma test_probe (hd : 0 < d) (hT : 4*d ≤ T) {g : Z → ℝ} (hg : ContDiff ℝ ∞ g)
    {D : ℝ} (hD : 0 < D) (hs : ∀ z : Z, D < ‖z.2‖ → g z = 0) :
    ATTestOn (probe T d g) T := by
  refine ⟨((gate_smooth T d).comp contDiff_fst).mul hg,d,T-d,D,hd,sub_lt_self T hd,hD,?_⟩
  intro t x h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  exact ⟨gate_support hd hT ha,le_of_not_gt (fun hx => hb (hs _ hx))⟩

lemma probe_deriv (T d : ℝ) {g : Z → ℝ} (hg : ContDiff ℝ ∞ g) (z : Z) (v : Ambient) :
    fderiv ℝ (probe T d g) z (1,v) = gate T d z.1 * fderiv ℝ g z (1,v) +
      (deriv (ramp d d) z.1-deriv (ramp (T-2*d) d) z.1)*g z := by
  have hu : HasDerivAt (fun s : ℝ => z + s • ((1:ℝ),v)) (1,v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((1:ℝ),v)).const_add z
  have hG := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hu
  have hp := ((gate_smooth T d).differentiable (by simp) _).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add z.1)
  have hf := (hp.mul hG)
  have hh : ContDiff ℝ ∞ (probe T d g) := ((gate_smooth T d).comp contDiff_fst).mul hg
  have hi := (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hu
  simp only [Function.comp_def,probe,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one,add_zero,
    zero_smul,zero_add] at hi hf
  have he := hi.unique hf
  rw [he,add_comm]
  congr 2
  exact deriv_sub ((ramp_smooth d d).differentiable (by simp) _)
    ((ramp_smooth (T-2*d) d).differentiable (by simp) _)

end ColdSheet.Three.Weak.SP
