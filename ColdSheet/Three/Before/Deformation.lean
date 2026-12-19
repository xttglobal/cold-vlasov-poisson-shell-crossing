/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Quadrature
import ColdSheet.Three.Before.Barrier

/-! # Closing the logarithmic estimate for the deformation -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology ContDiff
namespace ColdSheet.Three.BeforeTime
variable {K : Field} {φ : Potential} {X : Sheet} {T t α C k l : ℝ}

private lemma barrier_integral (ht : 0 ≤ t) (k l : ℝ) :
    (∫ s in Ico 0 t, k * barrier k l s * log (barrier k l s)) =
      barrier k l t / 2 - barrier k l 0 / 2 := by
  have hc : Continuous (barrier k l) := by unfold barrier; fun_prop
  have hd (s : ℝ) : HasDerivAt (fun r => barrier k l r / 2)
      (k * barrier k l s * log (barrier k l s)) s := by
    refine ((barrier_deriv k l s).div_const 2).congr_deriv ?_
    ring
  have hi : Continuous (fun s => k * barrier k l s * log (barrier k l s)) :=
    (continuous_const.mul hc).mul (hc.log fun _ => (exp_pos _).ne')
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hi.intervalIntegrable _ _)

private lemma accel_barrier (hk : 0 ≤ k) (hl : 0 ≤ l) (ht : t ∈ Ico 0 T)
    (hdf : ∀ s ∈ Ico 0 t, HolderBound (accelDeriv K X s) α
      (k * barrier k l s * log (barrier k l s) / (T-s))) (p q v : E) :
    ‖∫ s in Ico 0 t, (t-s) • (accelDeriv K X s p - accelDeriv K X s q) v‖ ≤
      (barrier k l t / 2 - barrier k l 0 / 2) * td p q ^ α * ‖v‖ := by
  have hc : Continuous (barrier k l) := by unfold barrier; fun_prop
  have hi : Continuous (fun s => k * barrier k l s * log (barrier k l s)) :=
    (continuous_const.mul hc).mul (hc.log fun _ => (exp_pos _).ne')
  have hint : IntegrableOn (fun s => k * barrier k l s * log (barrier k l s)) (Ico 0 t) :=
    hi.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← barrier_integral ht.1,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hint.mul_const _).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  have h₀ : 0 ≤ k * barrier k l s * log (barrier k l s) := by
    rw [barrier,log_exp]
    positivity
  have hτ := sub_pos.mpr (hs.2.trans ht.2)
  have h₁ : (t-s) * (k * barrier k l s * log (barrier k l s)/(T-s))
      ≤ k * barrier k l s * log (barrier k l s) := by
    rw [← mul_div_assoc,div_le_iff₀ hτ,mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) h₀
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
  refine (mul_le_mul_of_nonneg_left ((accelDeriv K X s p - accelDeriv K X s q).le_of_opNorm_le
    (hdf s hs p q) v) (sub_nonneg.mpr hs.2.le)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
    (rpow_nonneg (td_nonneg _ _) _)) (norm_nonneg _)

private lemma improved (h : SmoothSheet K φ X (Ico 0 T)) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hl : max 1 (2*T*C) ≤ l) (ht : t ∈ Ico 0 T)
    (hv : HolderBound (DV X 0) α C)
    (hdf : ∀ s ∈ Ico 0 t, HolderBound (accelDeriv K X s) α
      (k * barrier k l s * log (barrier k l s) / (T-s))) :
    HolderBound (A X t) α (barrier k l t / 2) := by
  have hl' : 0 ≤ l := zero_le_one.trans ((le_max_left _ _).trans hl)
  have h₀ : t*C ≤ barrier k l 0/2 := by
    have h₁ : 2*T*C ≤ barrier k l 0 :=
      (le_max_right _ _).trans (hl.trans (barrier_lower hk hl' le_rfl))
    linarith only [h₁,mul_le_mul_of_nonneg_right ht.2.le hC]
  intro p q
  have hd := rpow_nonneg (td_nonneg p q) α
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg (exp_pos _).le zero_le_two) hd) fun v => ?_
  rw [h.deformation_sub ht]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (accel_barrier hk hl' ht hdf p q v)).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((DV X 0 p - DV X 0 q).le_of_opNorm_le (hv p q) v) ht.1) le_rfl).trans ?_
  rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h₀]) hd) (norm_nonneg _)

/-- Only the upper force estimate is used to close the Hölder bound. -/
theorem deformation_holder (h : SmoothSheet K φ X (Ico 0 T)) (hT : 0 < T)
    (hα : α ≤ 1) (hk : 0 ≤ k)
    (hdf : ∀ s ∈ Ico 0 T, ∀ H : ℝ, exp 1 ≤ H → HolderBound (A X s) α H →
      HolderBound (accelDeriv K X s) α (k * H * log H / (T-s))) :
    ∃ B : ℝ, exp 1 ≤ B ∧ ∀ s ∈ Ico 0 T, HolderBound (A X s) α B := by
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hv := (h.2.1 0 h0).2.1.derivative
  obtain ⟨C,hC,hC'⟩ := smooth_holder hv ((slice_smooth h.2.2.2.1 h0).fderiv_right
    (m := ∞) (by simp))
  let L := max 1 (2*T*C)
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hb {l s : ℝ} (hl : L ≤ l) (hs : 0 ≤ s) : exp 1 ≤ barrier k l s := by
    refine le_trans ?_ (barrier_mono hk (hL.trans hl) hs)
    simp only [barrier,mul_zero,exp_zero,mul_one]
    exact exp_le_exp.mpr ((le_max_left _ _).trans hl)
  refine ⟨barrier k L T,hb le_rfl hT.le,?_⟩
  intro t ht
  have hboot (l) (hl : L ≤ l)
      (hh : ∀ s ∈ Icc 0 t, HolderBound (A X s) α (barrier k l s)) :
      ∀ s ∈ Icc 0 t, HolderBound (A X s) α (barrier k l s / 2) := by
    intro s hs
    have hs' : s ∈ Ico 0 T := Icc_subset_Ico_right ht.2 hs
    refine improved h hk hC hl hs' (hC' α hα) ?_
    intro r hr
    exact hdf r (Ico_subset_Ico_right hs'.2.le hr) _ (hb hl hr.1)
      (hh r ⟨hr.1,hr.2.le.trans hs.2⟩)
  have hfinal := barrier_close hk hL (h.local_holder ht hα) hboot t (right_mem_Icc.mpr ht.1)
  exact fun p q => (hfinal p q).trans (mul_le_mul_of_nonneg_right (barrier_mono hk hL ht.2.le)
    (rpow_nonneg (td_nonneg _ _) _))

end ColdSheet.Three.BeforeTime
