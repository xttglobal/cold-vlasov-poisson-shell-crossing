/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Quadrature
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Barrier for the rough Hölder norm

The loss of two powers in the acceleration is recovered by integrating
twice. Uniformity on a compact prefix is obtained by reducing the
coefficient of the exponential a fixed positive amount at each step. -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.BeforeTime
variable {T t s l k C : ℝ}

def R (T l t : ℝ) := exp (l * (T-t)^(-(3:ℝ)/5))
def R₁ (T l t : ℝ) := R T l t * (3/5*l*(T-t)^(-(8:ℝ)/5))
def R₂ (T l t : ℝ) := R T l t *
  ((3/5*l)^2 * (T-t)^(-(16:ℝ)/5) + 3/5*l*(8/5)*(T-t)^(-(13:ℝ)/5))

lemma deriv_R (ht : t < T) (l : ℝ) : HasDerivAt (R T l) (R₁ T l t) t := by
  have h := ((hasDerivAt_id' t).const_sub T).rpow_const (p := -(3:ℝ)/5)
    (Or.inl (sub_pos.mpr ht).ne')
  refine ((h.const_mul l).exp).congr_deriv ?_
  rw [R₁,R,show -(3:ℝ)/5-1 = -8/5 by norm_num]
  ring

lemma deriv_R₁ (ht : t < T) (l : ℝ) : HasDerivAt (R₁ T l) (R₂ T l t) t := by
  have h := ((hasDerivAt_id' t).const_sub T).rpow_const (p := -(8:ℝ)/5)
    (Or.inl (sub_pos.mpr ht).ne')
  refine ((deriv_R ht l).mul (h.const_mul (3/5*l))).congr_deriv ?_
  have he : (T-t)^(-(16:ℝ)/5) = (T-t)^(-(8:ℝ)/5) * (T-t)^(-(8:ℝ)/5) := by
    rw [← rpow_add (sub_pos.mpr ht)]
    norm_num
  rw [R₂,R₁,he,show -(8:ℝ)/5-1 = -13/5 by norm_num]
  ring

lemma R₂_majorizes (ht : t < T) (hl : 0 ≤ l) (hk : 6*k ≤ l) :
    k*l*(T-t)^(-(16:ℝ)/5)*R T l t ≤ R₂ T l t/2 := by
  have hτ := sub_pos.mpr ht
  have ha : 2*(k*l) ≤ (3/5*l)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hk hl,sq_nonneg l]
  rw [R₂,le_div_iff₀ zero_lt_two,mul_comm _ (R T l t),mul_assoc, mul_comm _ (2:ℝ),
    ← mul_assoc 2]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ha (rpow_nonneg hτ.le _)).trans
    (le_add_of_nonneg_right (by positivity))) (exp_pos _).le

lemma R₂_cont (ht : t < T) (l : ℝ) : ContinuousOn (R₂ T l) (Icc 0 t) := by
  have hc : ContinuousOn (R T l) (Icc 0 t) :=
    fun s hs => (deriv_R (hs.2.trans_lt ht) l).continuousAt.continuousWithinAt
  have hp (a : ℝ) : ContinuousOn (fun s => (T-s)^a) (Icc 0 t) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs =>
      Or.inl (sub_pos.mpr (hs.2.trans_lt ht)).ne'
  exact hc.mul ((continuousOn_const.mul (hp _)).add (continuousOn_const.mul (hp _)))

lemma R₂_integral (ht : t ∈ Ico 0 T) (l : ℝ) :
    (∫ s in Ico 0 t, (t-s) * (R₂ T l s / 2)) =
      R T l t / 2 - (R T l 0 + t*R₁ T l 0)/2 := by
  let f := fun s => (R T l s + (t-s)*R₁ T l s)/2
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivAt f ((t-s)*(R₂ T l s/2)) s := by
    have h := hs.2.trans_lt ht.2
    refine (((deriv_R h l).add (((hasDerivAt_id' s).const_sub t).mul
      (deriv_R₁ h l))).div_const 2).congr_deriv ?_
    ring
  have hi : ContinuousOn (fun s => (t-s)*(R₂ T l s/2)) (Icc 0 t) :=
    (continuousOn_const.sub continuousOn_id).mul ((R₂_cont ht.2 l).div_const _)
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by rwa [uIcc_of_le ht.1] at hs))
    (hi.intervalIntegrable_of_Icc ht.1)
  simpa only [f,sub_self,zero_mul,add_zero,sub_zero] using he

lemma R_close {L α : ℝ} {M : ℝ → E → Mat} (ht : t ∈ Ico 0 T) (hL : 0 ≤ L)
    (hbound : ∃ B : ℝ, ∀ s ∈ Icc 0 t, HolderBound (M s) α B)
    (hboot : ∀ l : ℝ, L ≤ l → (∀ s ∈ Icc 0 t, HolderBound (M s) α (R T l s)) →
      ∀ s ∈ Icc 0 t, HolderBound (M s) α (R T l s / 2)) :
    HolderBound (M t) α (R T L t) := by
  let a := -(3:ℝ)/5
  let d := log 2 / (T-t)^a
  have ht' := sub_pos.mpr ht.2
  have hT := ht.1.trans_lt ht.2
  have hd : 0 < d := div_pos (log_pos (by norm_num)) (rpow_pos_of_pos ht' _)
  obtain ⟨B,hB⟩ := hbound
  obtain ⟨n,hn⟩ := exists_nat_gt ((B / T^a) / d)
  let P := fun (n : ℕ) => ∀ s ∈ Icc 0 t, HolderBound (M s) α (R T (L+n*d) s)
  have hp : P n := by
    intro s hs p q
    have hτ := sub_pos.mpr (hs.2.trans_lt ht.2)
    have hb : B ≤ (L+n*d)*(T-s)^a := by
      refine ((div_lt_iff₀ (rpow_pos_of_pos hT a)).mp ((div_lt_iff₀ hd).mp hn)).le.trans ?_
      exact mul_le_mul (le_add_of_nonneg_left hL)
        (rpow_le_rpow_of_nonpos hτ (sub_le_self T hs.1) (by unfold a; norm_num))
        (rpow_nonneg hT.le _) (by positivity)
    have h' : B ≤ R T (L+n*d) s :=
      hb.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    exact (hB s hs p q).trans (mul_le_mul_of_nonneg_right h' (rpow_nonneg (td_nonneg _ _) _))
  have hzero (m : ℕ) (h : P m) : P 0 := by
    induction m with
    | zero => exact h
    | succ m ih =>
      apply ih
      have hhalf := hboot _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)) h
      intro s hs p q
      have hτ := sub_pos.mpr (hs.2.trans_lt ht.2)
      have he : exp (d*(T-s)^a) ≤ 2 := by
        refine (exp_le_exp.mpr ?_).trans_eq (exp_log (by norm_num))
        refine (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos ht' (sub_le_sub_left hs.2 _) (by unfold a; norm_num)) hd.le).trans_eq ?_
        exact div_mul_cancel₀ _ (rpow_pos_of_pos ht' a).ne'
      refine (hhalf _ hs p q).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (td_nonneg _ _) _))
      rw [R,R,Nat.cast_succ,add_mul (m:ℝ) 1 d,one_mul,← add_assoc,add_mul,exp_add,div_le_iff₀ zero_lt_two]
      exact mul_le_mul_of_nonneg_left he (exp_pos _).le
  simpa only [Nat.cast_zero,zero_mul,add_zero] using hzero n hp t (right_mem_Icc.mpr ht.1)

end ColdSheet.Three.BeforeTime
