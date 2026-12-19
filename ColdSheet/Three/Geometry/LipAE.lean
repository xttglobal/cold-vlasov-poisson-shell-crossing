/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Essential derivative bounds are genuine Lipschitz bounds

Test translated segments against a norming functional, and apply the
one-dimensional fundamental theorem on almost every translate.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace ColdSheet.Three.Geometry

lemma ae_parallel_lines {P : E → Prop} (hP : ∀ᵐ x ∂volume, P x) (v : E) :
    ∀ᵐ z ∂volume, ∀ᵐ t : ℝ ∂volume, P (z + t • v) := by
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hgood : ∀ᵐ z ∂volume, ∀ᵐ t : ℝ ∂volume, z + t • v ∉ N := by
    have hm' : MeasurableSet {x : E × ℝ | x.1 + x.2 • v ∉ N} :=
      hm.compl.preimage (measurable_fst.add (measurable_snd.smul measurable_const))
    apply (Measure.ae_ae_comm (p := fun z t => z + t • v ∉ N) hm').mpr
    refine Eventually.of_forall fun t => ?_
    have hN : ∀ᵐ x ∂volume, x ∉ N := by simp only [ae_iff, not_not, setOf_mem_eq, hz]
    exact (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hN
  filter_upwards [hgood] with z h
  filter_upwards [h] with t ht
  exact of_not_not fun hbad => ht (hs hbad)

lemma line_lip {f : Field} {C : ℝ≥0} (hl : LipschitzWith C f) {k : ℝ}
    (z v : E) (h : ∀ᵐ t : ℝ ∂volume, DifferentiableAt ℝ f (z + t • v) ∧
      ‖fderiv ℝ f (z + t • v)‖ ≤ k) : ‖f (z + v) - f z‖ ≤ k * ‖v‖ := by
  obtain ⟨l, hl1, hle⟩ := exists_dual_vector' ℝ (f (z + v) - f z)
  let p (t : ℝ) := z + t • v
  let g := l ∘ f ∘ p
  have hlp : LipschitzWith _ p :=
    (LipschitzWith.const z).add (ContinuousLinearMap.toSpanSingleton ℝ v).lipschitz
  have hac : AbsolutelyContinuousOnInterval g 0 1 :=
    (l.lipschitz.comp (hl.comp hlp)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hb : ∀ᵐ t ∂volume, deriv g t ≤ k * ‖v‖ := by
    filter_upwards [h] with t ht
    have hp : HasDerivAt p v t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add z
    have hd : HasDerivAt g (l (fderiv ℝ f (p t) v)) t := l.hasFDerivAt.comp_hasDerivAt t
      (ht.1.hasFDerivAt.comp_hasDerivAt t hp)
    rw [hd.deriv]
    have h1 := l.le_opNorm (fderiv ℝ f (p t) v)
    rw [hl1, one_mul, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (((fderiv ℝ f (p t)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))))
  have hI := intervalIntegral.integral_mono_ae (a := (0:ℝ)) (b := 1) zero_le_one
    hac.intervalIntegrable_deriv (intervalIntegrable_const (c := k * ‖v‖)) hb
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const] at hI
  simp only [g, Function.comp_apply, p, one_smul, zero_smul, add_zero, ← map_sub, hle,
    RCLike.ofReal_real_eq_id, id_eq, sub_zero] at hI
  exact hI

theorem lip_of_ae_bound {f : Field} {C : ℝ≥0} (hl : LipschitzWith C f) {k : ℝ}
    (h : ∀ᵐ x ∂volume, ‖fderiv ℝ f x‖ ≤ k) (p q : E) :
    ‖f p - f q‖ ≤ k * ‖p - q‖ := by
  have hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := hl.ae_differentiableAt
  have he := ae_parallel_lines (hd.and h) (p-q)
  have hb : ∀ᵐ z ∂volume, ‖f (z + (p-q)) - f z‖ ≤ k * ‖p-q‖ :=
    he.mono fun z hz => line_lip hl z (p-q) hz
  have hc : IsClosed {z | ‖f (z + (p-q)) - f z‖ ≤ k * ‖p-q‖} :=
    isClosed_le ((hl.continuous.comp (continuous_id.add continuous_const)).sub
      hl.continuous).norm continuous_const
  have hq : ‖f (q + (p-q)) - f q‖ ≤ k * ‖p-q‖ :=
    hc.closure_subset (Measure.dense_of_ae hb q)
  rwa [show q + (p-q) = p by abel] at hq

end ColdSheet.Three.Geometry
