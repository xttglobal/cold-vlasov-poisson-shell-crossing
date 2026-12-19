/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # A telescoping estimate for the second differences of a sine wave

With d equal to the frequency times the current scale, the two bounds
for the second difference fit under 24 d times the increment of 1/(1+d)
as the scale halves. This removes the need to choose a frequency cutoff.
-/
noncomputable section
open Real
namespace ColdSheet.Three.Density

lemma scale_pos (j : ℕ) : 0 < scale j := pow_pos (inv_pos.mpr zero_lt_two) _

lemma scale_succ (j : ℕ) : scale (j + 1) = scale j / 2 := by
  rw [scale, scale, pow_succ, div_eq_mul_inv]

lemma modulus_nonneg (g : Field) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ modulus g r :=
  mul_nonneg (inv_nonneg.mpr hr) (Real.iSup_nonneg fun _ =>
    Real.iSup_nonneg fun _ => norm_nonneg _)

lemma modulus_le (g : Field) {r L : ℝ} (hr : 0 < r)
    (h : ∀ q v : E, ‖v‖ ≤ r → ‖secondDiff g q v‖ ≤ r * L) : modulus g r ≤ L := by
  letI : Nonempty {v : E // ‖v‖ ≤ r} := ⟨⟨0, (norm_zero : ‖(0 : E)‖ = 0).le.trans hr.le⟩⟩
  apply (inv_mul_le_iff₀ hr).mpr
  exact ciSup_le fun q => ciSup_le fun v => h q v v.property

lemma sum_modulus_le (g : Field) (p : ℕ → ℝ) {B : ℝ}
    (h₀ : 0 ≤ p 0) (hB : ∀ j, p j ≤ B)
    (hd : ∀ j q v, ‖v‖ ≤ scale j →
      ‖secondDiff g q v‖ ≤ scale j * (p (j+1) - p j)) (n : ℕ) :
    ∑ j ∈ Finset.range n, modulus g (scale j) ≤ B := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (p (j+1) - p j) :=
      Finset.sum_le_sum fun j _ => modulus_le g (scale_pos j) (hd j)
    _ = p n - p 0 := Finset.sum_range_sub p n
    _ ≤ B := (sub_le_self _ h₀).trans (hB n)

lemma bNorm_le (φ : Potential) (p : ℕ → ℝ) {A B : ℝ}
    (ha : ∀ q, ‖u₀ φ q‖ ≤ A) (h₀ : 0 ≤ p 0) (hB : ∀ j, p j ≤ B)
    (hd : ∀ j q v, ‖v‖ ≤ scale j →
      ‖secondDiff (u₀ φ) q v‖ ≤ scale j * (p (j+1) - p j)) :
    bNorm φ ≤ A + B :=
  add_le_add (ciSup_le ha)
    (Real.tsum_le_of_sum_range_le (fun j => modulus_nonneg _ (scale_pos j).le)
      (sum_modulus_le _ p h₀ hB hd))

/-- The exact second difference after factoring out the amplitude. -/
lemma sin_diff_le (a b d : ℝ) (hbd : |b| ≤ d) :
    |sin (a+b) + sin (a-b) - 2 * sin a| ≤
      24 * d * (1 / (1 + d / 2) - 1 / (1 + d)) := by
  have hd := (abs_nonneg b).trans hbd
  have h₂ : 0 < 2 + d := by linarith
  have h₁ : 0 < 1 + d := by linarith
  have hh : 0 < 1 + d / 2 := by linarith
  have he : 24 * d * (1 / (1 + d / 2) - 1 / (1 + d)) =
      24 * d^2 / ((2 + d) * (1 + d)) := by
    field_simp
    ring
  rw [he, sin_add, sin_sub,
    show sin a * cos b + cos a * sin b + (sin a * cos b - cos a * sin b) - 2 * sin a =
      -(sin a * (2 * (1 - cos b))) by ring,
    abs_neg, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (cos_le_one b)))]
  refine (mul_le_of_le_one_left (mul_nonneg zero_le_two (sub_nonneg.mpr (cos_le_one b)))
    (abs_sin_le_one a)).trans ?_
  apply (le_div_iff₀ (mul_pos h₂ h₁)).mpr
  rcases le_total d 1 with hd' | hd'
  · have hb2 : b^2 ≤ d^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hbd 2
    have hs : 2 * (1 - cos b) ≤ d^2 := by
      linarith [one_sub_sq_div_two_le_cos (x := b)]
    have hk : (2 + d) * (1 + d) ≤ 24 := by
      have hm := mul_le_mul (show 2 + d ≤ 3 by linarith) (show 1 + d ≤ 2 by linarith)
        h₁.le (by norm_num)
      linarith
    exact (mul_le_mul hs hk (mul_pos h₂ h₁).le (sq_nonneg d)).trans_eq (mul_comm _ _)
  · have hs : 2 * (1 - cos b) ≤ 4 := by linarith [neg_one_le_cos b]
    have hk : (2 + d) * (1 + d) ≤ (3*d) * (2*d) :=
      mul_le_mul (by linarith) (by linarith) h₁.le (by linarith)
    exact (mul_le_mul hs hk (mul_pos h₂ h₁).le (by norm_num)).trans_eq (by ring)

def weight (ω B : ℝ) (j : ℕ) : ℝ := B * (1 / (1 + ω * scale j))

lemma weight_bounds {ω B : ℝ} (hw : 0 ≤ ω) (hb : 0 ≤ B) (j : ℕ) :
    0 ≤ weight ω B j ∧ weight ω B j ≤ B := by
  have hn := mul_nonneg hw (scale_pos j).le
  have ha : 1 ≤ 1 + ω * scale j := le_add_of_nonneg_right hn
  exact ⟨mul_nonneg hb (div_nonneg zero_le_one (zero_le_one.trans ha)),
    mul_le_of_le_one_right hb ((div_le_one (zero_lt_one.trans_le ha)).mpr ha)⟩

def sinusoid (i : Fin 3) (ω a : ℝ) : Field :=
  fun q => (a * sin (ω * q i)) • EuclideanSpace.single i (1 : ℝ)

lemma sine_norm (i : Fin 3) (ω a : ℝ) (ha : 0 ≤ a) (q : E) :
    ‖sinusoid i ω a q‖ ≤ a := by
  rw [sinusoid, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  simpa using mul_le_of_le_one_right ha (abs_sin_le_one (ω * q i))

lemma sine_second (i : Fin 3) (ω a : ℝ) (hw : 0 ≤ ω) (ha : 0 ≤ a)
    (j : ℕ) (q v : E) (hv : ‖v‖ ≤ scale j) :
    ‖secondDiff (sinusoid i ω a) q v‖ ≤ scale j *
      (weight ω (24*a*ω) (j+1) - weight ω (24*a*ω) j) := by
  have hv' : |ω * v i| ≤ ω * scale j := by
    rw [abs_mul, abs_of_nonneg hw, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le v i).trans hv) hw
  have hb := mul_le_mul_of_nonneg_left (sin_diff_le (ω * q i) (ω * v i) _ hv') ha
  simp only [secondDiff, sinusoid, PiLp.add_apply, PiLp.sub_apply, mul_add, mul_sub,
    ← add_smul, smul_smul, ← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs]
  rw [show a * sin (ω * q i + ω * v i) + a * sin (ω * q i - ω * v i) -
      2 * (a * sin (ω * q i)) =
      a * (sin (ω * q i + ω * v i) + sin (ω * q i - ω * v i) - 2 * sin (ω * q i)) by ring,
      abs_mul, abs_of_nonneg ha]
  refine hb.trans_eq ?_
  rw [weight, weight, scale_succ, ← mul_div_assoc]
  ring

end ColdSheet.Three.Density
