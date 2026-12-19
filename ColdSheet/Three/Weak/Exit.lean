/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Growth
import ColdSheet.Three.Weak.Moments
import Mathlib.Analysis.PSeries

/-! # Section 10.2. A running path error cannot leave zero

Suppose D₁(t) ≥ exp(-L). At the earlier time x where Dₘ first reaches
exp(-2L), the growth estimate costs at least 1/(C log L) units of time.
Use the fixed interpolation inequality with k = exp(-3L) to get
D₁(x) ≥ exp(-5L). This iteration only tracks one scalar D₁, and does
not need the asymptotic expansion of the moving interpolation exponent. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace ColdSheet.Three.Weak

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : ℝ → Ω → ℝ} {a b C L₀ : ℝ}

private theorem interpolate_band {u v w L : ℝ}
    (hy : 2 * exp (-3 * L) * v ≤ u + exp (-3 * L) ^ 2 * w)
    (hv : v = exp (-2 * L)) (hw : w ≤ exp L) :
    exp (-5 * L) ≤ u := by
  have h1 : exp (-3 * L) * v = exp (-5 * L) := by rw [hv, ← exp_add]; congr 1; ring
  have h2 : exp (-3 * L) ^ 2 * w ≤ exp (-5 * L) := by
    refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq ?_
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [mul_assoc, h1] at hy
  linarith only [hy, h2]

theorem earlier_level (hv : ∀ t ∈ Icc a b, MemLp (V t) 2 μ)
    (hmv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ᵐ z ∂μ, ‖V x z‖ ≤ ‖V y z‖)
    (hc : 0 < C) (hg : GrowthEstimate (moment μ V) a b C L₀)
    {t L : ℝ} (ht : t ∈ Icc a b) (hL : 0 < L) (hl : 3 ≤ log L) (hL₀ : L₀ ≤ L)
    (h2 : growthD (moment μ V) a 2 b ≤ exp L)
    (hh : exp (-L) ≤ growthD (moment μ V) a 1 t) :
    ∃ x ∈ Icc a t, exp (-(5 * L)) ≤ growthD (moment μ V) a 1 x ∧
      1 ≤ C * log L * (t - x) := by
  let m := 1 + 1 / log L
  have hlp : 0 < log L := lt_of_lt_of_le (by norm_num) hl
  have hm : m ∈ Icc (1 : ℝ) (4/3) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) hl
    exact ⟨le_add_of_nonneg_right (one_div_pos.mpr hlp).le, by unfold m; linarith⟩
  have hm' : m ∈ Icc (1 : ℝ) 2 := ⟨hm.1, hm.2.trans (by norm_num)⟩
  have hi {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
      IntegrableOn (moment μ V p) (Icc a b) :=
    (moment_mono hv hmv hp).integrableOn_isCompact isCompact_Icc
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hh' : exp (-L) ≤ growthD (moment μ V) a m t := by
    refine hh.trans (setIntegral_mono_on ((hi ⟨le_rfl, one_le_two⟩).mono_set hsub)
      ((hi hm').mono_set hsub) measurableSet_Icc ?_)
    exact fun s hs => moment_lower (hv s (hsub hs)) hm'
  obtain ⟨x, hx, he, hgap⟩ := band_time hL hlp hc hL₀ ht (hi hm')
    (fun _ _ => moment_nonneg _ _ _ _) hg hh'
  refine ⟨x, hx, ?_, hgap⟩
  have hx' := hsub hx
  have hxsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx'.2
  have h2m := growthD_mono (hi ⟨one_le_two, le_rfl⟩) (fun _ _ => moment_nonneg _ _ _ _)
  have hy := growthD_young (a := a) (b := x) (μ := μ) (V := V)
    (fun s hs => hv s (hxsub hs))
    (fun s hs u hu => hmv s (hxsub hs) u (hxsub hu)) hm (exp_pos (-3 * L)).le
  rw [← neg_mul]
  exact interpolate_band hy he ((h2m hx' ⟨ht.1.trans ht.2, le_rfl⟩ hx'.2).trans h2)

/-- An abstract harmonic-series argument. A scalar function that can be
traced backwards over all fivefold scales with the indicated time cost
has no positive value at the right endpoint. -/
theorem no_exit {D : ℝ → ℝ} {L : ℝ} (hab : a ≤ b) (hc : 0 < C) (h5 : 5 ≤ L)
    (hh : exp (-L) ≤ D b)
    (step : ∀ t ∈ Icc a b, ∀ l : ℝ, L ≤ l → exp (-l) ≤ D t →
      ∃ x ∈ Icc a t, exp (-(5*l)) ≤ D x ∧ 1 ≤ C * log l * (t - x)) :
    False := by
  have hL : 0 < L := by linarith
  have hlog : 0 < log L := Real.log_pos (by linarith)
  let l := fun n : ℕ => (5:ℝ)^n * L
  have hl (n : ℕ) : L ≤ l n :=
    le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num))
  have hlog' (n : ℕ) : log (l n) ≤ ((n : ℝ) + 1) * log L := by
    unfold l
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) hL.ne', Real.log_pow, add_mul, one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num : (0:ℝ) < 5) h5) (Nat.cast_nonneg n)) _
  have hi (n : ℕ) : ∃ t ∈ Icc a b, exp (-(l n)) ≤ D t ∧
      (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)) ≤ C * log L * (b - t) := by
    induction n with
    | zero => exact ⟨b, ⟨hab, le_rfl⟩, by simpa [l] using hh, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht, hdt, hp⟩ := ih
      obtain ⟨x, hx, he, hg⟩ := step t ht (l n) (hl n) hdt
      refine ⟨x, ⟨hx.1, hx.2.trans ht.2⟩, ?_, ?_⟩
      · rwa [show l (n + 1) = 5 * l n by unfold l; rw [pow_succ]; ring]
      have hn : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
      have hgain : 1 / ((n : ℝ) + 1) ≤ C * log L * (t - x) := by
        rw [div_le_iff₀ hn]
        refine hg.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlog' n) hc.le) (sub_nonneg.mpr hx.2)).trans_eq ?_)
        ring
      rw [Finset.sum_range_succ]
      exact (add_le_add hp hgain).trans_eq (by ring)
  obtain ⟨n, hn⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (C * log L * (b - a)))).exists
  obtain ⟨t, ht, _, hp⟩ := hi n
  exact hn.not_ge (hp.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ht.1 b) (mul_nonneg hc.le hlog.le)))

/-- End of §10.2, including the interpolation over the path law. The
integrated first moment of any such running error vanishes. -/
theorem growth_forces_zero (hab : a ≤ b) (hc : 0 < C)
    (hv : ∀ t ∈ Icc a b, MemLp (V t) 2 μ)
    (hmv : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ᵐ z ∂μ, ‖V x z‖ ≤ ‖V y z‖)
    (hg : GrowthEstimate (moment μ V) a b C L₀) :
    growthD (moment μ V) a 1 b = 0 := by
  have hn : 0 ≤ growthD (moment μ V) a 1 b :=
    integral_nonneg fun _ => moment_nonneg _ _ _ _
  by_contra hne
  have hpos := lt_of_le_of_ne hn (Ne.symm hne)
  have hchoice : ∀ᶠ L : ℝ in atTop, 5 ≤ L ∧ L₀ ≤ L ∧ 3 ≤ log L ∧
      growthD (moment μ V) a 2 b ≤ exp L ∧ exp (-L) < growthD (moment μ V) a 1 b :=
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hpos)))))
  obtain ⟨L, h5, h0, hl, h2, hh⟩ := hchoice.exists
  apply no_exit hab hc h5 hh.le (D := growthD (moment μ V) a 1)
  intro t ht l hll hh'
  have hL : 0 < L := by linarith only [h5]
  exact earlier_level hv hmv hc hg ht (hL.trans_le hll)
    (hl.trans (Real.log_le_log hL hll)) (h0.trans hll)
    (h2.trans (exp_le_exp.mpr hll)) hh'

end ColdSheet.Three.Weak
