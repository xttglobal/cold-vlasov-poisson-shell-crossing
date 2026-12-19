/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Regular
import ColdSheet.Three.Cross.Term

/-! # The variation of the two blocks in the chart derivative -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry.Paired

def cost (w : Window) (s a d r : ℝ) :=
  d ^ w.α (max s a) + (d/r)^(1/3:ℝ) * (1-Real.log d)

variable {X Y : Sheet} {w : Window} {p q u v : E} {s a t d r ε M N H V : ℝ}

lemma cost_bound (w : Window) (s a : ℝ) (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1) :
    d/r ≤ cost w s a d r ∧ d ^ w.α (max s a) ≤ cost w s a d r ∧
    (d/r)^(1/3:ℝ) * (1-Real.log d) ≤ cost w s a d r := by
  have hr' := hd.trans_le hdr
  have h₁ : d/r ≤ (d/r)^(1/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hd hr') ((div_le_one hr').mpr hdr) (by norm_num : (1/3:ℝ) ≤ 1)
  have h₂ : 1 ≤ 1-Real.log d := by
    linarith only [Real.log_nonpos hd.le (hdr.trans hr)]
  have h₃ := h₁.trans (le_mul_of_one_le_right (by positivity) h₂)
  have h₄ : (d/r)^(1/3:ℝ)*(1-Real.log d) ≤ cost w s a d r :=
    le_add_of_nonneg_left (Real.rpow_nonneg hd.le (w.α (max s a)))
  exact ⟨h₃.trans h₄,le_add_of_nonneg_right ((div_pos hd hr').le.trans h₃),h₄⟩

lemma later_space (hy : MapClass X Y w t) (hH : 0 < H) (hB : w.BStar ≤ H)
    (ha : a ∈ w.interval t) (hd : 0 < d) (hM : 0 < M) (hu : td u v ≤ M*d) :
    ‖A Y a u-A Y a v‖ ≤ H*(M+1)*d^w.α a := by
  obtain ⟨_,ha',_,h⟩ := class_slice hy le_rfl hB ha
  have ha₀ := hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 _ ha).1.1
  have h₁ := Real.rpow_le_rpow (td_nonneg u v) (hu.trans
    (by linarith only [hd] : M*d ≤ (M+1)*d)) ha₀
  rw [Real.mul_rpow (by positivity) hd.le] at h₁
  have h₂ : (M+1)^w.α a ≤ M+1 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hM] : 1 ≤ M+1) (by linarith only [ha'] : w.α a ≤ 1)
  rw [mul_assoc]
  exact (h u v).trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))) hH.le)

lemma grad_change (hy : MapClass X Y w t) (hR : Regular Y w t N)
    (hN : 0 < N) (hH : 0 < H) (hB : w.BStar ≤ H)
    (hs : s ∈ w.interval t) (ha : a ∈ w.interval t)
    (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1) (hM : 0 < M)
    (hu : td u v ≤ M*d) (ht : |s-a| ≤ M*d/r) :
    ‖A Y s u-A Y a v‖ ≤ (N*M + H*(M+1))*cost w s a d r := by
  obtain ⟨h₁,h₂,_⟩ := cost_bound w s a hd hdr hr
  rw [mul_div_assoc] at ht
  have h₃ (x) := ((hR _ hs).2.2.2 _ ha x v).1.trans
    (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left h₁ hM.le)) hN.le)
  rw [add_mul,mul_assoc N]
  rcases le_total s a with h|h
  · rw [max_eq_right h] at h₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A Y a u) _).trans
      (add_le_add (h₃ u) ((later_space hy hH hB ha hd hM hu).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity))))
  · rw [max_eq_left h] at h₂
    rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A Y s v) _).trans
      (add_le_add ((later_space hy hH hB hs hd hM hu).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity))) (h₃ v))

lemma vel_change (hR : Regular Y w t N) (hN : 0 < N) (hM : 0 < M) (hV : 0 < V)
    (ha : a ∈ w.interval t) (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1)
    (hu : td u v ≤ M*d) (hp : td p q ≤ d)
    (hv : ‖(Y.v s p-Y.v s u)-(Y.v a p-Y.v a u)‖ ≤ V*r*(d/r)^(1/3:ℝ)*(1-Real.log d)) :
    ‖Y.v s u-Y.v s p-(Y.v a v-Y.v a q)‖/r ≤ (V+N*(M+1))*cost w s a d r := by
  have hr' := hd.trans_le hdr
  obtain ⟨h₁,_,h₃⟩ := cost_bound w s a hd hdr hr
  have h₄ := ((hR _ ha).2.2.1 u v).trans (mul_le_mul_of_nonneg_left hu hN.le)
  have h₅ := ((hR _ ha).2.2.1 p q).trans (mul_le_mul_of_nonneg_left hp hN.le)
  have h₆ := (norm_sub_le _ _).trans (add_le_add h₄ h₅)
  rw [sub_sub_sub_comm] at h₆
  rw [← norm_neg,show -((Y.v s p-Y.v s u)-(Y.v a p-Y.v a u)) =
    Y.v s u-Y.v s p-(Y.v a u-Y.v a p) by abel] at hv
  refine (div_le_div_of_nonneg_right
    ((norm_sub_le_norm_sub_add_norm_sub _ (Y.v a u-Y.v a p) _).trans (add_le_add hv h₆)) hr'.le).trans ?_
  rw [add_mul V]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₃ hV.le)
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ N*(M+1))))
  exact le_of_eq (by field_simp)

end ColdSheet.Three.Geometry.Paired
