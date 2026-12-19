/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Dyadic
import ColdSheet.Three.Kernel.PeriodicBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-! A smooth periodic correction built by a contracting dyadic series.
Subtracting one constant in each term controls order zero. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

def normalize (f : Potential) : Potential := fun x => f x - f 0

def levels (f : Potential) : ℕ → Potential
  | 0 => normalize f
  | n+1 => normalize (transfer (levels f n))

def correction (f : Potential) : Potential := fun x => ∑' n, levels f n x

theorem periodic_levels {f : Potential} (hp : Periodic3 f) (n : ℕ) :
    Periodic3 (levels f n) := by
  induction n with
  | zero => exact fun x y h => congrArg (· - f 0) (hp x y h)
  | succ n ih =>
    exact fun x y h => congrArg (· - transfer (levels f n) 0) (periodic_transfer ih x y h)

theorem smooth_levels {f : Potential} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (levels f n) := by
  induction n with
  | zero => exact hf.sub contDiff_const
  | succ n ih => exact (smooth_transfer ih).sub contDiff_const

theorem levels_zero (f : Potential) (n : ℕ) : levels f n 0 = 0 := by
  cases n <;> simp [levels, normalize]

theorem normalize_deriv {f : Potential} (hf : ContDiff ℝ ∞ f) {j : ℕ} (hj : j ≠ 0) (x : E) :
    iteratedFDeriv ℝ j (normalize f) x = iteratedFDeriv ℝ j f x := by
  change iteratedFDeriv ℝ j (f - fun _ => f 0) x = _
  rw [iteratedFDeriv_sub_apply (contDiffAt_infty.mp hf.contDiffAt j) contDiffAt_const,
    iteratedFDeriv_const_of_ne hj, Pi.zero_apply, sub_zero]

theorem level_decay_high {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    {j : ℕ} (hj : 3 ≤ j) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, ‖iteratedFDeriv ℝ j (levels f n) x‖ ≤ C * ((2 : ℝ)⁻¹)^n := by
  have hd : Continuous (iteratedFDeriv ℝ j f) :=
    (contDiff_infty.mp hf j).continuous_iteratedFDeriv le_rfl
  have ht : Periodic3 (iteratedFDeriv ℝ j f) := by
    intro a b he
    have hu : (fun z => f (z + (b-a))) = f := by
      funext z
      exact hp _ _ (by rw [proj_add, proj_sub, he, sub_self, add_zero])
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) j (b-a) a
    rw [hu, show a + (b-a) = b by abel] at h
    exact h
  obtain ⟨C,hC⟩ := ht.bounded hd
  have hc := (norm_nonneg _).trans (hC 0)
  have hj' : j ≠ 0 := by omega
  refine ⟨C,hc,?_⟩
  intro n
  induction n with
  | zero =>
    intro x
    rw [levels, normalize_deriv hf hj', pow_zero, mul_one]
    exact hC x
  | succ n ih =>
    intro x
    have hn := smooth_transfer (smooth_levels hf n)
    rw [levels, normalize_deriv hn hj', pow_succ, ← mul_assoc, mul_comm _ (2 : ℝ)⁻¹]
    exact transfer_decay (smooth_levels hf n) hj (by positivity) ih x

theorem level_decay {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, ‖iteratedFDeriv ℝ j (levels f n) x‖ ≤ C * ((2 : ℝ)⁻¹)^n := by
  by_cases h : 3 ≤ j
  · exact level_decay_high hp hf h
  obtain ⟨C,hC,hb⟩ := level_decay_high hp hf (le_refl 3)
  have h₂ (n : ℕ) := lower_bound (periodic_levels hp n) (smooth_levels hf n)
    (j := 1) (by positivity) (hb n)
  have h₁ (n : ℕ) := lower_bound (periodic_levels hp n) (smooth_levels hf n)
    (j := 0) (by positivity) (h₂ n)
  have h₀ (n : ℕ) (x : E) := periodic_diff_bound (periodic_levels hp n) (smooth_levels hf n)
    (by positivity) (h₁ n) x
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · refine ⟨3 * (3 * C), by positivity, fun n x => ?_⟩
    simpa only [levels_zero, sub_zero, norm_iteratedFDeriv_zero, mul_assoc] using h₀ n x
  · refine ⟨3 * (3 * C), by positivity, fun n x => ?_⟩
    simpa only [mul_assoc] using h₁ n x
  · refine ⟨3 * C, by positivity, fun n x => ?_⟩
    simpa only [mul_assoc] using h₂ n x

theorem geometric_decay (C : ℝ) : Summable (fun n : ℕ => C * ((2 : ℝ)⁻¹)^n) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_left C

theorem correction_smooth {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (correction f) := by
  choose C _ hbound using level_decay hp hf
  exact contDiff_tsum (N := ⊤) (f := levels f) (smooth_levels hf)
    (fun j _ => geometric_decay (C j)) (fun j n x _ => hbound j n x)

theorem correction_periodic {f : Potential} (hp : Periodic3 f) : Periodic3 (correction f) := by
  intro x y h
  exact tsum_congr fun n => periodic_levels hp n _ _ h

theorem correction_summable {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) (x : E) :
    Summable fun n => levels f n x := by
  obtain ⟨C,_,hb⟩ := level_decay hp hf 0
  exact .of_norm_bounded (geometric_decay C) (fun n => by
    simpa only [norm_iteratedFDeriv_zero] using hb n x)

theorem transfer_series {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) (x : E) :
    HasSum (fun n => transfer (levels f n) x) (transfer (correction f) x) := by
  have h (i : Bits) := (correction_summable hp hf (half i x)).hasSum
  exact (hasSum_sum (s := Finset.univ) (fun i _ => h i)).const_smul ((2 : ℝ)⁻¹)

theorem correction_eq {f : Potential} (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) (x : E) :
    correction f x = f x - f 0 + (transfer (correction f) x - transfer (correction f) 0) := by
  have hs : HasSum (fun n => levels f (n+1) x)
      (transfer (correction f) x - transfer (correction f) 0) :=
    (transfer_series hp hf x).sub (transfer_series hp hf 0)
  unfold correction at *
  rw [(correction_summable hp hf x).tsum_eq_zero_add, hs.tsum_eq]
  rfl

end ColdSheet.Three.Kernel
