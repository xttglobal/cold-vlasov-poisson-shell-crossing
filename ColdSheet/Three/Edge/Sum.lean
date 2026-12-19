/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Graded

/-! The endpoint cost is summable on both sides of d/W. -/
noncomputable section
open Set Finset
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (scale_pos scale_succ)

variable {d W β a A r : ℝ}

lemma edge_weight_ineq (hW : 0 < W) (hW1 : W ≤ 1) (hd : 0 < d)
    (hb : β ≤ a) (ha : a ≤ A) (hA : A ≤ 1/2) (hr : 0 < r) :
    min W (d/r) * r^a ≤ W^(1-A) * d^a * (min (r/(d/W)) ((d/W)/r))^β := by
  have h₀ := div_pos hd hW
  have h₁ : W * (d/W)^a ≤ W^(1-A) * d^a := by
    rw [Real.div_rpow hd.le hW.le, mul_div_assoc', mul_comm W, mul_div_assoc,
      show W / W^a = W^(1-a) by rw [Real.rpow_sub hW,Real.rpow_one], mul_comm (d ^ a)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hW hW1 (sub_le_sub_left ha 1)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rcases le_total r (d/W) with h|h
  · have hr' := (div_le_one h₀).mpr h
    have hg := Real.rpow_le_rpow_of_exponent_ge (div_pos hr h₀) hr' hb
    rw [min_eq_left (hr'.trans ((one_le_div hr).mpr h))]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ r^a)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ W * (d/W)^a))
    rw [Real.div_rpow hr.le h₀.le, mul_assoc, mul_div_cancel₀ _ (by positivity : (d/W)^a ≠ 0)]
  · have hr' := (div_le_one hr).mpr h
    have hba : β ≤ 1-a := by linarith only [hb,ha,hA]
    have hg := Real.rpow_le_rpow_of_exponent_ge (div_pos h₀ hr) hr' hba
    rw [min_eq_right (hr'.trans ((one_le_div h₀).mpr h))]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ r^a)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ W * (d/W)^a))
    rw [Real.rpow_sub (div_pos h₀ hr),Real.rpow_one,Real.div_rpow h₀.le hr.le]
    exact le_of_eq (by field_simp)

lemma edge_index (hd : 0 < d) :
    ∃ n : ℕ, ∀ j : ℕ, min (scale j/d) (d/scale j) ≤ 2 * scale ((j:ℤ)-n).natAbs := by
  rcases le_total d 1 with h|h
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hd h
      (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    change scale (n+1) < d at hn
    rw [scale_succ] at hn
    refine ⟨n,fun j => ?_⟩
    rcases le_total n j with h|h
    · rw [← scale_ratio h]
      exact (min_le_left _ _).trans ((div_le_div_of_nonneg_left (scale_pos j).le
        (half_pos (scale_pos n)) hn.le).trans_eq (by ring))
    · rw [← Int.natAbs_neg ((j:ℤ)-n),neg_sub,← scale_ratio h]
      exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right hn' (scale_pos j).le).trans
        (le_mul_of_one_le_left (div_nonneg (scale_pos n).le (scale_pos j).le) (by norm_num)))
  · refine ⟨0,fun j => ?_⟩
    simp only [Nat.cast_zero,sub_zero,Int.natAbs_natCast]
    exact (min_le_left _ _).trans ((div_le_self (scale_pos j).le h).trans
      (le_mul_of_one_le_left (scale_pos j).le (by norm_num)))

lemma ratio_sum (hb : 0 < β) (hb1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → ∀ m : ℕ,
    ∑ j ∈ range m, (min (scale j/d) (d/scale j))^β ≤ C := by
  let u := ((2:ℝ)⁻¹)^β
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  let T := ∑' k : ℤ, geomCost u k
  have hT : 0 ≤ T := tsum_nonneg fun _ => by unfold geomCost; positivity
  refine ⟨2*T+1,by positivity,?_⟩
  intro d hd m
  obtain ⟨n,hn⟩ := edge_index hd
  let f := fun j : ℕ => (j:ℤ)-n
  have hf : Function.Injective f := fun i j h => by unfold f at h; omega
  have hsum : ∑ j ∈ range m, geomCost u (f j) ≤ T := by
    rw [← Finset.sum_image (f := geomCost u) (hf.injOn (s := ↑(range m)))]
    exact (geom_summable hu hu').sum_le_tsum _ (fun k _ => by unfold geomCost; positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum zero_le_two).trans
    (le_add_of_nonneg_right zero_le_one))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := scale_pos j
  have he := Real.rpow_le_rpow (by positivity) (hn j) hb.le
  have hs (k : ℕ) : scale k ^ β = u^k := by
    rw [scale,← Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num)]
  rw [Real.mul_rpow (by norm_num) (scale_pos _).le,hs] at he
  exact he.trans (mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) hb1)
    (le_mul_of_one_le_left (pow_nonneg hu.le _) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      (pow_nonneg hu.le _) zero_le_two)

theorem edge_sum (hb : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ a A W d : ℝ, β ≤ a → a ≤ A → A ≤ 1/2 → W ∈ Icc (0:ℝ) 1 →
      0 < d → ∀ m : ℕ, ∑ j ∈ range m, min W (d/scale j) * scale j ^ a ≤ C * (W^(1-A)*d^a) := by
  by_cases hb1 : β ≤ 1
  · obtain ⟨C,hC,h⟩ := ratio_sum hb hb1
    refine ⟨C,hC,?_⟩
    intro a A W d ha ha' hA hW hd m
    rcases hW.1.eq_or_lt with he|hw
    · subst W
      have hz (j : ℕ) : min (0:ℝ) (d/scale j) = 0 :=
        min_eq_left (div_nonneg hd.le (scale_pos j).le)
      rw [sum_eq_zero (fun j _ => by rw [hz,zero_mul])]
      positivity
    rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (d/W) (div_pos hd hw) m)
      (by positivity : 0 ≤ W^(1-A)*d^a))
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => edge_weight_ineq hw hW.2 hd ha ha' hA (scale_pos j)
  exact ⟨1,one_pos,fun _ _ _ _ ha ha' hA => False.elim (hb1
    (ha.trans (ha'.trans (hA.trans (by norm_num)))))⟩

end ColdSheet.Three.Geometry
