/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Interpolate
import ColdSheet.Three.Geometry.Distance

/-! # Interpolation at the length scale ε⁸ -/
noncomputable section
open Set Real
namespace ColdSheet.Three.Early
variable {B ε : ℝ} {f g : E → Mat}

lemma holder_interpolate (he : ε ∈ Ioc (0:ℝ) 1) (hB : 1 ≤ B)
    (hs : ∀ q, ‖f q‖ ≤ ε^(1/2:ℝ))
    (hl : ∀ p q, ‖f p - f q‖ ≤ B/ε^5 * td p q) :
    HolderBound f (1/32) (2*B * ε^(1/4:ℝ)) := by
  have hε := he.1
  have hB' := zero_lt_one.trans_le hB
  have hsup (q) : ‖f q‖ ≤ B * ε^(1/2:ℝ) * (ε^8) ^ ((1:ℝ)-1) := by
    rw [sub_self,Real.rpow_zero,mul_one]
    exact (hs q).trans (le_mul_of_one_le_left (by positivity) hB)
  have hh : HolderBound f 1 (B * ε^(1/2:ℝ) / ε^8) := by
    intro p q
    rw [Real.rpow_one]
    refine (hl p q).trans (mul_le_mul_of_nonneg_right ?_ (td_nonneg p q))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε^3 ≤ ε^(1/2:ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)
    rw [show (8:ℕ) = 3+5 by rfl,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hB'.le) (by positivity)
  have hh' := BeforeTime.interpolate (pow_pos hε 8) (β := 1/32) (by norm_num) (by norm_num)
    (by positivity) hsup hh
  have heq : (ε^8) ^ ((1:ℝ)-1/32-1) = ε ^ (-(1/4):ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hε.le]
    norm_num
  rw [heq,show 2 * (B * ε ^ (1 / 2 : ℝ)) * ε ^ (-(1 / 4) : ℝ) =
    2*B * ε ^ (1 / 4 : ℝ) by
      rw [← mul_assoc, mul_assoc (2*B),← Real.rpow_add hε]; norm_num] at hh'
  exact hh'

lemma holder_error (he : ε ∈ Ioc (0:ℝ) 1) {C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hp : Periodic3 f)
    (hf : ∀ p q, ‖f p - f q‖ ≤ B/ε^5 * ‖p-q‖)
    (hg : ∀ p q, ‖g p - g q‖ ≤ C * td p q)
    (hs : ∀ q, ‖f q - g q‖ ≤ ε^(1/2:ℝ)) :
    HolderBound (f-g) (1/32) (2*(B+C) * ε^(1/4:ℝ)) := by
  refine holder_interpolate he (hB.trans (le_add_of_nonneg_right hC)) hs ?_
  intro p q
  obtain ⟨z,hz,hd⟩ := Geometry.nearest p q
  have hh := hf z q
  rw [hp z p hz,hd] at hh
  rw [Pi.sub_apply, Pi.sub_apply,sub_sub_sub_comm,add_div,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add hh ((hg p q).trans
    (mul_le_mul_of_nonneg_right ?_ (td_nonneg _ _))))
  exact le_div_self hC (pow_pos he.1 5) (pow_le_one₀ he.1.le he.2)

end ColdSheet.Three.Early
