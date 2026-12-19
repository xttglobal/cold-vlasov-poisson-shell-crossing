/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.ClockBarrier

/-! # Uniform propagation of the Hölder seminorm through an integrable clock

Adapt the estimate in Density/WeightedBarrier to independent spatial
exponent α and time exponent β, as required by a weaker Jacobian floor. -/
noncomputable section
open Set MeasureTheory Real ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Approx
open Density

variable {K : Field} {φ : Potential} {X : Sheet} {U T t α β b k l C L : ℝ}

private lemma weighted_accel (hk : 0 ≤ k) (hl : 0 ≤ l) (ht : t ∈ Ico 0 T) (hU : T ≤ U)
    (hb : 0 < b) (he : 2*b = 1-β)
    (hdf : ∀ s ∈ Ico 0 t, let H := barrier (k*clockCost U b) l (clock T b s)
      HolderBound (accelDeriv K X s) α (k * H * log H * (1+|log (T-s)|) * (T-s)^(-1-β)))
    (p q v : E) :
    ‖∫ s in Ico 0 t, (t-s) • (accelDeriv K X s p - accelDeriv K X s q) v‖ ≤
      (barrier (k*clockCost U b) l (clock T b t)/2 - barrier (k*clockCost U b) l 0/2) *
        td p q ^ α * ‖v‖ := by
  obtain ⟨hi,hint⟩ := clock_integral ht hb (k*clockCost U b) l
  rw [← hint,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hi.mul_const _).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
  refine (mul_le_mul_of_nonneg_left ((accelDeriv K X s p - accelDeriv K X s q).le_of_opNorm_le
    (hdf s hs p q) v) (sub_nonneg.mpr hs.2.le)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (rpow_nonneg (td_nonneg _ _) _)) (norm_nonneg _)
  let H := barrier (k*clockCost U b) l (clock T b s)
  have hp : 0 ≤ k * H * log H := by unfold H barrier; rw [log_exp]; positivity
  unfold clockGrowth
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (clock_majorant hU ht hs hb he) hp).trans_eq (by unfold H; ring))
  unfold H
  ring

private lemma improve_weighted (h : SmoothSheet K φ X (Ico 0 T)) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (ht : t ∈ Ico 0 T) (hU : T ≤ U) (hb : 0 < b) (he : 2*b = 1-β)
    (hC : 0 ≤ C) (h₀ : 2*T*C ≤ exp l) (hv : HolderBound (DV X 0) α C)
    (hdf : ∀ s ∈ Ico 0 t, let H := barrier (k*clockCost U b) l (clock T b s)
      HolderBound (accelDeriv K X s) α (k * H * log H * (1+|log (T-s)|) * (T-s)^(-1-β))) :
    HolderBound (A X t) α (barrier (k*clockCost U b) l (clock T b t) / 2) := by
  have h₁ : 2*T*C ≤ barrier (k*clockCost U b) l 0 := by
    simpa only [barrier,mul_zero,exp_zero,mul_one] using h₀
  intro p q
  have hd := rpow_nonneg (td_nonneg p q) α
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg (exp_pos _).le zero_le_two) hd) fun v => ?_
  rw [h.deformation_sub ht]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl
    (weighted_accel hk hl ht hU hb he hdf p q v)).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((DV X 0 p - DV X 0 q).le_of_opNorm_le (hv p q) v) ht.1) le_rfl).trans ?_
  rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h₁,mul_le_mul_of_nonneg_right ht.2.le hC]) hd) (norm_nonneg _)

theorem weighted_bound (hU : 0 < U) (hα : α ∈ Ioo (0:ℝ) 1) (hβ : β < 1) (hk : 0 ≤ k) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {K : Field} {φ : Potential} {X : Sheet} {T C L : ℝ},
      SmoothSheet K φ X (Ico 0 T) → T ≤ U → 0 ≤ C → 1 ≤ L → 2*T*C ≤ exp L →
      HolderBound (DV X 0) α C →
      (∀ s ∈ Ico 0 T, ∀ H : ℝ, exp 1 ≤ H → HolderBound (A X s) α H →
        HolderBound (accelDeriv K X s) α (k * H * log H * (1+|log (T-s)|) * (T-s)^(-1-β))) →
      ∀ s ∈ Ico 0 T, HolderBound (A X s) α (exp (B*L)) := by
  let b := (1-β)/2
  have hb := half_pos (sub_pos.mpr hβ)
  have he : 2*b = 1-β := by unfold b; ring
  let K' := k * clockCost U b
  have hk' : 0 ≤ K' := mul_nonneg hk (clockCost_pos hU hb).le
  let V := U^b/b
  have hv : 0 < V := by unfold V b; exact div_pos (rpow_pos_of_pos hU _) hb
  refine ⟨exp (2*K'*V),one_le_exp_iff.mpr (by positivity),?_⟩
  intro K φ X T C L h hT hC hL h₀ hvel hdf t ht
  have hu (s) (hs : s ∈ Icc 0 t) : clock T b s ∈ Icc 0 V :=
    clock_bounds hb (Icc_subset_Ico_right ht.2 hs) hT
  have hboot (l) (hl : L ≤ l)
      (hh : ∀ s ∈ Icc 0 t, HolderBound (A X s) α (barrier K' l (clock T b s))) :
      ∀ s ∈ Icc 0 t, HolderBound (A X s) α (barrier K' l (clock T b s)/2) := by
    intro s hs
    have hl' := zero_le_one.trans (hL.trans hl)
    refine improve_weighted h hk hl' (Icc_subset_Ico_right ht.2 hs) hT hb he hC
      (h₀.trans (exp_le_exp.mpr hl)) hvel ?_
    intro r hr
    have hr' : r ∈ Icc 0 t := ⟨hr.1,hr.2.le.trans hs.2⟩
    refine hdf r (Icc_subset_Ico_right ht.2 hr') _ ?_ (hh r hr')
    refine le_trans ?_ (barrier_mono hk' hl' (hu r hr').1)
    simpa only [barrier,mul_zero,exp_zero,mul_one] using exp_le_exp.mpr (hL.trans hl)
  have hl' := zero_le_one.trans hL
  have hfinal := clock_close hk' hl' hu (h.local_holder ht hα.2.le) hboot t (right_mem_Icc.mpr ht.1)
  have hmax := barrier_mono hk' hl' (hu t (right_mem_Icc.mpr ht.1)).2
  rw [mul_comm _ L]
  exact fun p q => (hfinal p q).trans (mul_le_mul_of_nonneg_right hmax (rpow_nonneg (td_nonneg _ _) _))

theorem deformation_holder_weighted (h : SmoothSheet K φ X (Ico 0 T)) (hT : 0 < T)
    (hα : α ∈ Ioo (0:ℝ) 1) (hβ : β < 1) (hk : 0 ≤ k)
    (hdf : ∀ s ∈ Ico 0 T, ∀ H : ℝ, exp 1 ≤ H → HolderBound (A X s) α H →
      HolderBound (accelDeriv K X s) α (k * H * log H * (1+|log (T-s)|) * (T-s)^(-1-β))) :
    ∃ B : ℝ, exp 1 ≤ B ∧ ∀ s ∈ Ico 0 T, HolderBound (A X s) α B := by
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  obtain ⟨C,hC,hC'⟩ := smooth_holder (h.2.1 0 h0).2.1.derivative
    ((slice_smooth h.2.2.2.1 h0).fderiv_right (m := ∞) (by simp))
  let L := max 1 (2*T*C)
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨B,hB,hw⟩ := weighted_bound hT hα hβ hk
  have h₀ := (show 2*T*C ≤ L from le_max_right _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp L))
  exact ⟨exp (B*L),exp_le_exp.mpr (one_le_mul_of_one_le_of_one_le hB hL),
    hw h le_rfl hC hL h₀ (hC' _ hα.2.le) hdf⟩

end ColdSheet.Three.Approx
