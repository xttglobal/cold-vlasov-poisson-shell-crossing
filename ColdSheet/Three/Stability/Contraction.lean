/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Weights
import ColdSheet.Three.Limit.Rate
import ColdSheet.Three.Geometry.Distance

/-! # Finite contraction down to the consistency scale

On near pairs only the time increment of the error is estimated. On far
pairs the discrepancy of the two smoothing lengths costs a uniform error.
This avoids estimating any label derivative of that discrepancy. -/
noncomputable section
open Set Filter
namespace ColdSheet.Three.Stability
open Sheet
variable {X Y : Sheet} {α : ℝ → ℝ} {s T L B b : ℝ}

lemma gain_le {a h d : ℝ} (hd : 0 ≤ d) : gain a h d ≤ d^a :=
  mul_le_of_le_one_right (Real.rpow_nonneg hd _) (min_le_left _ _)

lemma gain_lower {a h d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hh : h ≤ 1) :
    d^a * Real.sqrt h ≤ gain a h d :=
  mul_le_mul_of_nonneg_left (cap_ge_sqrt hh hd hd1) (Real.rpow_nonneg hd _)

theorem increment (hx : Regularity X (Icc 0 T)) (hy : Regularity Y (Icc 0 T))
    (hvx : Limit.velocityBound X T L) (hvy : Limit.velocityBound Y T L)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr : r ∈ Icc 0 t) (p q : E) :
    ‖pair X Y t p q - pair X Y r p q‖ ≤ 2*L * td p q * (t-r) := by
  let v := fun u => (Y.v u p - Y.v u q) - (X.v u p - X.v u q)
  have hd : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun i => pair X Y i p q) (v u) (Icc 0 T) u := by
    intro u hu
    have dx := (hx.1 u hu).2.2
    have dy := (hy.1 u hu).2.2
    exact ((dy p).sub (dy q)).sub ((dx p).sub (dx q))
  have hb (u) (hu : u ∈ Icc 0 T) : ‖v u‖ ≤ 2*L * td p q := by
    rw [two_mul,add_mul]
    refine (norm_sub_le _ _).trans ?_
    simpa only [sub_self,abs_zero,zero_add] using add_le_add (hvy u hu u hu p q) (hvx u hu u hu p q)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show r ∈ Icc 0 T from ⟨hr.1,hr.2.trans ht.2⟩) ht
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2)] at h

theorem contract (hL : 0 ≤ L) (hB : B ∈ Ioc (0:ℝ) 1)
    (hα : ∀ t ∈ Icc s T, α t ∈ Icc (0:ℝ) 1)
    (hsmall : 2*L * Real.sqrt (T-s) ≤ 1/2) (hs : T-s ≤ 1)
    (hinc : ∀ t ∈ Icc s T, ∀ r ∈ Icc s t, ∀ p q,
      ‖pair X Y t p q - pair X Y r p q‖ ≤ 2*L * td p q * (t-r))
    (hfar : ∀ b ∈ Icc B 1, Control X Y α s T (3*b/4) →
      ∀ t ∈ Icc s T, ∀ r ∈ Icc s t, ∀ p q, 0 < td p q → b ≤ td p q ^ (1-α t) →
        ‖pair X Y t p q - pair X Y r p q‖ ≤ 5*b/8 * gain (α t) (t-r) (td p q)) :
    Control X Y α s T B := by
  have hn (b) (hb : 0 ≤ b) (t) (ht : t ∈ Icc s T) (r) (hr : r ∈ Icc s t) (p q)
      (hd : td p q ≤ b * td p q ^ α t) :
      ‖pair X Y t p q - pair X Y r p q‖ ≤ 5*b/8 * gain (α t) (t-r) (td p q) := by
    have hc := sub_le_sub ht.2 hr.1
    have hh := sub_nonneg.mpr hr.2
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc)
      (by positivity : 0 ≤ 2*L)).trans hsmall
    refine (hinc _ ht _ hr p q).trans ?_
    calc
      _ = 2*L * Real.sqrt (t-r) * td p q * Real.sqrt (t-r) := by
        rw [mul_right_comm (2*L) _ (td p q),mul_assoc (2*L*td p q),Real.mul_self_sqrt hh]
      _ ≤ 1/2 * (b * td p q ^ α t) * Real.sqrt (t-r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h hd (td_nonneg _ _) (by norm_num)) (Real.sqrt_nonneg _)
      _ = b/2 * (td p q ^ α t * Real.sqrt (t-r)) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (gain_lower (td_nonneg p q) (td_le_one p q) (hc.trans hs))
        (mul_nonneg (Real.rpow_nonneg (td_nonneg _ _) _) (Real.sqrt_nonneg _)) (by positivity)
  let a := (7/8:ℝ)
  have ha : 0 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  have hctrl : ∀ n : ℕ, B ≤ a^n → Control X Y α s T (3*a^n/4) := by
    intro n
    induction n with
    | zero =>
      intro _ t ht r hr p q
      rw [pow_zero]
      have hd := Real.rpow_le_rpow_of_exponent_ge' (td_nonneg p q) (td_le_one p q)
        (hα t ht).1 (hα t ht).2
      rw [Real.rpow_one] at hd
      exact (hn 1 zero_le_one t ht r hr p q (by rwa [one_mul])).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (gain_nonneg (td_nonneg _ _) (td_le_one _ _)))
    | succ n ih =>
      intro hBn t ht r hr p q
      have h0 := pow_pos ha n
      have hh : a^n ∈ Icc B 1 := ⟨hBn.trans (pow_le_pow_of_le_one ha.le ha'.le (Nat.le_succ _)),
        pow_le_one₀ ha.le ha'.le⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 5*a^n/8 ≤ 3*a^(n+1)/4 from by
        rw [pow_succ]; change _ ≤ 3*(a^n*(7/8))/4; linarith) (gain_nonneg (td_nonneg p q) (td_le_one p q)))
      by_cases hd : 0 < td p q
      · rcases le_total (a^n) (td p q ^ (1-α t)) with h | h
        · exact hfar _ hh (ih hh.1) t ht r hr p q hd h
        rw [Real.rpow_sub hd,Real.rpow_one] at h
        exact hn _ h0.le t ht r hr p q ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp h)
      · exact hn _ h0.le t ht r hr p q ((le_of_not_gt hd).trans
          (mul_nonneg h0.le (Real.rpow_nonneg (td_nonneg _ _) _)))
  obtain ⟨n,hn',hn''⟩ := exists_nat_pow_near_of_lt_one hB.1 hB.2 ha ha'
  have hb : 3*a^n/4 ≤ B := by
    rw [pow_succ] at hn'
    have hh : 0 < a^n := pow_pos ha _
    change a^n*(7/8) < B at hn'
    linarith
  exact fun t ht r hr p q => (hctrl n hn'' t ht r hr p q).trans
    (mul_le_mul_of_nonneg_right hb (gain_nonneg (td_nonneg _ _) (td_le_one _ _)))

end ColdSheet.Three.Stability
