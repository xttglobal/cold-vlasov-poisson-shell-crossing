/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.BarrierClock

/-! # A logarithmic barrier on bounded clocks -/
noncomputable section
open Set MeasureTheory Real ColdSheet.Three.BeforeTime
namespace ColdSheet.Three.Density

variable {T U α b k l t : ℝ}

lemma clock_close {M : ℝ → E → Mat} {c : ℝ → ℝ} {L : ℝ}
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hc : ∀ s ∈ Icc 0 t, c s ∈ Icc 0 U)
    (hbound : ∃ B : ℝ, ∀ s ∈ Icc 0 t, HolderBound (M s) α B)
    (hboot : ∀ l : ℝ, L ≤ l →
      (∀ s ∈ Icc 0 t, HolderBound (M s) α (barrier k l (c s))) →
      ∀ s ∈ Icc 0 t, HolderBound (M s) α (barrier k l (c s) / 2)) :
    ∀ s ∈ Icc 0 t, HolderBound (M s) α (barrier k L (c s)) := by
  let d := log 2 / exp (2*k*U)
  have hd : 0 < d := div_pos (log_pos one_lt_two) (exp_pos _)
  obtain ⟨B,hB⟩ := hbound
  obtain ⟨n,hn⟩ := exists_nat_gt (B/d)
  let P := fun (n : ℕ) => ∀ s ∈ Icc 0 t, HolderBound (M s) α (barrier k (L+n*d) (c s))
  have hL' (n : ℕ) : L ≤ L+n*d := le_add_of_nonneg_right (by positivity)
  have hp : P n := by
    intro s hs p q
    have hb : B ≤ L+n*d := ((div_lt_iff₀ hd).mp hn).le.trans (le_add_of_nonneg_left hL)
    exact (hB s hs p q).trans (mul_le_mul_of_nonneg_right (hb.trans
      (barrier_lower hk (hL.trans (hL' n)) (hc s hs).1)) (rpow_nonneg (td_nonneg _ _) _))
  have hzero (m : ℕ) (h : P m) : P 0 := by
    induction m with
    | zero => exact h
    | succ m ih =>
      apply ih
      have hhalf := hboot _ (hL' (m+1)) h
      intro s hs p q
      have he : exp (d * exp (2*k*c s)) ≤ 2 := by
        refine (exp_le_exp.mpr ?_).trans_eq (exp_log zero_lt_two)
        refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hc s hs).2 (by positivity))) hd.le).trans_eq ?_
        exact div_mul_cancel₀ _ (exp_pos _).ne'
      refine (hhalf _ hs p q).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg _ _) _))
      rw [barrier,barrier,Nat.cast_succ,add_mul (m:ℝ) 1 d,one_mul,← add_assoc,add_mul,
        exp_add,div_le_iff₀ zero_lt_two]
      exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  simpa only [P,Nat.cast_zero,zero_mul,add_zero] using hzero n hp

def clockGrowth (T b k l s : ℝ) :=
  k * barrier k l (clock T b s) * log (barrier k l (clock T b s)) * clockRate T b s

lemma clock_integral (ht : t ∈ Ico 0 T) (hb : 0 < b) (k l : ℝ) :
    IntegrableOn (clockGrowth T b k l) (Ico 0 t) ∧
    (∫ s in Ico 0 t, clockGrowth T b k l s) =
      barrier k l (clock T b t) / 2 - barrier k l 0 / 2 := by
  have hc : ContinuousOn (clock T b) (Icc 0 t) :=
    fun s hs => (clock_deriv hb (hs.2.trans_lt ht.2)).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun s => barrier k l (clock T b s)) (Icc 0 t) :=
    (continuousOn_const.mul ((continuousOn_const.mul hc).rexp)).rexp
  have hr : ContinuousOn (clockRate T b) (Icc 0 t) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs =>
      Or.inl (sub_pos.mpr (hs.2.trans_lt ht.2)).ne'
  have hi : ContinuousOn (clockGrowth T b k l) (Icc 0 t) :=
    ((continuousOn_const.mul hg).mul (hg.log fun _ _ => (exp_pos _).ne')).mul hr
  refine ⟨hi.integrableOn_Icc.mono_set Ico_subset_Icc_self,?_⟩
  have hd (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => barrier k l (clock T b u)/2) (clockGrowth T b k l s) s := by
    refine (((barrier_deriv k l _).comp s (clock_deriv hb (hs.2.trans_lt ht.2))).div_const 2).congr_deriv ?_
    unfold clockGrowth
    ring
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by rwa [uIcc_of_le ht.1] at hs)) (hi.intervalIntegrable_of_Icc ht.1)
  simpa only [clock_zero] using he

end ColdSheet.Three.Density
