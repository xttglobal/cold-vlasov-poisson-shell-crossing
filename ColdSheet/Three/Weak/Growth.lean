/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The time cost of growing a moment, §10.2

Using the right upper slope of the time primitive lets the running velocity
moments be merely integrable. The differential inequality need only hold
above a specified threshold. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace ColdSheet.Three.Weak

variable {N : ℝ → ℝ → ℝ} {m a b : ℝ}

theorem growthD_zero (N : ℝ → ℝ → ℝ) (a m : ℝ) : growthD N a m a = 0 := by
  simp [growthD]

theorem growthD_mono (hi : IntegrableOn (N m) (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ N m t) : MonotoneOn (growthD N a m) (Icc a b) := by
  intro x _ y hy hxy
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
  refine setIntegral_mono_set (hi.mono_set hsub) ?_ (Icc_subset_Icc le_rfl hxy).eventuallyLE
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => hn t (hsub ht)

private theorem primitive_increment (hi : IntegrableOn (N m) (Icc a b))
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    growthD N a m y - growthD N a m x = ∫ s in x..y, N m s := by
  have hi' {z : ℝ} (hz : z ∈ Icc a b) : IntervalIntegrable (N m) volume a z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl hz.2))
  rw [← intervalIntegral.integral_interval_sub_left (hi' ⟨hx.trans hxy, hy⟩)
    (hi' ⟨hx, hxy.trans hy⟩)]
  simp only [growthD, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le (hx.trans hxy)]

/-- Grönwall above a cut-off, with no differentiability of the velocity moment. -/
theorem gronwall_above {x y K d : ℝ} (hi : IntegrableOn (N m) (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ N m t) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (hK : 0 ≤ K) (hd : d ≤ growthD N a m x)
    (hg : ∀ t ∈ Icc a b, d ≤ growthD N a m t → N m t ≤ K * growthD N a m t) :
    growthD N a m y ≤ growthD N a m x * exp (K * (y - x)) := by
  let D := growthD N a m
  have hm : MonotoneOn D (Icc a b) := growthD_mono hi hn
  have hc : ContinuousOn D (Icc x y) :=
    (intervalIntegral.continuousOn_primitive_Icc hi).mono (Icc_subset_Icc hx hy)
  have hx' : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
  have hs : ∀ u ∈ Ico x y, ∀ r, K * D u < r →
      ∃ᶠ z in 𝓝[>] u, (z - u)⁻¹ * (D z - D u) < r := by
    intro u hu r hr
    have hmem : Icc x y ∈ 𝓝[>] u :=
      mem_of_superset (Ioc_mem_nhdsGT hu.2) (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc hu.1 le_rfl))
    have hlim : Tendsto (fun z => K * D z) (𝓝[>] u) (𝓝 (K * D u)) :=
      ((hc u ⟨hu.1, hu.2.le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))).const_mul K
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT hu.2, hlim.eventually (gt_mem_nhds hr)] with z hz hzr
    have zu : z ∈ Icc a b := ⟨(hx.trans hu.1).trans hz.1.le, hz.2.trans hy⟩
    refine lt_of_le_of_lt ?_ hzr
    rw [inv_mul_le_iff₀ (sub_pos.mpr hz.1)]
    change growthD N a m z - growthD N a m u ≤ _
    rw [primitive_increment hi (hx.trans hu.1) hz.1.le zu.2]
    have his : IntervalIntegrable (N m) volume u z :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1.le).mpr
        (hi.mono_set (Icc_subset_Icc (hx.trans hu.1) zu.2))
    have hbnd : ∀ s ∈ Icc u z, N m s ≤ K * D z := by
      intro s hs'
      have hxs := hu.1.trans hs'.1
      have hsab : s ∈ Icc a b := ⟨hx.trans hxs, hs'.2.trans zu.2⟩
      exact (hg s hsab (hd.trans (hm hx' hsab hxs))).trans
        (mul_le_mul_of_nonneg_left (hm hsab zu hs'.2) hK)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on hz.1.le his
        (intervalIntegrable_const (c := K * D z)) hbnd)
  have h := le_gronwallBound_of_liminf_deriv_right_le (f' := fun t => K * D t)
    (δ := D x) (ε := 0) (K := K) hc hs le_rfl (fun _ _ => by simp) y ⟨hxy, le_rfl⟩
  rwa [gronwallBound_ε0] at h

/-- Crossing the band [exp(-2L), exp(-L)] takes at least 1/(C log L).
The proposition's lower threshold is only exp(-3L). -/
theorem band_time {L L₀ C t : ℝ} (hL : 0 < L) (hl : 0 < log L) (hc : 0 < C)
    (hL₀ : L₀ ≤ L) (ht : t ∈ Icc a b)
    (hi : IntegrableOn (N (1 + 1 / log L)) (Icc a b))
    (hn : ∀ s ∈ Icc a b, 0 ≤ N (1 + 1 / log L) s)
    (hg : GrowthEstimate N a b C L₀)
    (hh : exp (-L) ≤ growthD N a (1 + 1 / log L) t) :
    ∃ x ∈ Icc a t, growthD N a (1 + 1 / log L) x = exp (-2 * L) ∧
      1 ≤ C * log L * (t - x) := by
  let m := 1 + 1 / log L
  have hd : ContinuousOn (growthD N a m) (Icc a t) :=
    (intervalIntegral.continuousOn_primitive_Icc hi).mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.1 hd
    (show exp (-2 * L) ∈ Icc (growthD N a m a) (growthD N a m t) from
      ⟨by rw [growthD_zero]; exact (exp_pos _).le,
        (exp_le_exp.mpr (by linarith : -2 * L ≤ -L)).trans hh⟩)
  refine ⟨x, hx, he, ?_⟩
  have hd' : exp (-3 * L) ≤ growthD N a m x := by
    rw [he, exp_le_exp]; linarith
  have h := gronwall_above hi hn hx.1 hx.2 ht.2 (K := C * L * log L)
    (mul_nonneg (mul_nonneg hc.le hL.le) hl.le) hd' (hg L hL₀)
  have hh' := hh.trans h
  rw [he, ← exp_add, exp_le_exp] at hh'
  apply le_of_mul_le_mul_left _ hL
  linarith only [hh']

end ColdSheet.Three.Weak
