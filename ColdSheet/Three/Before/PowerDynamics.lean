/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.PowerBarrier
import ColdSheet.Three.Before.Interpolate

/-! # Time integration of the rough spatial estimates -/
noncomputable section
open Set MeasureTheory Real
open scoped ContDiff
namespace ColdSheet.Three.BeforeTime
variable {K : Field} {φ : Potential} {X : Sheet} {T t α k l C : ℝ}

private lemma accel_R (hl : 0 ≤ l) (hk : 6*k ≤ l) (ht : t ∈ Ico 0 T)
    (hdf : ∀ s ∈ Ico 0 t, HolderBound (accelDeriv K X s) α
      (k*l*(T-s)^(-(16:ℝ)/5)*R T l s)) (p q v : E) :
    ‖∫ s in Ico 0 t, (t-s) • (accelDeriv K X s p - accelDeriv K X s q) v‖ ≤
      (R T l t / 2 - (R T l 0 + t*R₁ T l 0)/2) * td p q ^ α * ‖v‖ := by
  have hi : ContinuousOn (fun s => (t-s)*(R₂ T l s/2)) (Icc 0 t) :=
    (continuousOn_const.sub continuousOn_id).mul ((R₂_cont ht.2 l).div_const _)
  have hint : IntegrableOn (fun s => (t-s)*(R₂ T l s/2)) (Ico 0 t) := hi.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [← R₂_integral ht,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hint.mul_const _).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
  refine (mul_le_mul_of_nonneg_left ((accelDeriv K X s p - accelDeriv K X s q).le_of_opNorm_le
    (hdf s hs p q) v) (sub_nonneg.mpr hs.2.le)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R₂_majorizes (hs.2.trans ht.2) hl hk) (sub_nonneg.mpr hs.2.le))
    (rpow_nonneg (td_nonneg _ _) _)) (norm_nonneg _)

lemma improve_R (h : SmoothSheet K φ X (Ico 0 T)) (hl : 0 ≤ l) (hk : 6*k ≤ l)
    (hC : 0 ≤ C) (h₁ : 2*T*C ≤ R T l 0) (ht : t ∈ Ico 0 T)
    (hv : HolderBound (DV X 0) α C)
    (hdf : ∀ s ∈ Ico 0 t, HolderBound (accelDeriv K X s) α
      (k*l*(T-s)^(-(16:ℝ)/5)*R T l s)) :
    HolderBound (A X t) α (R T l t / 2) := by
  have hT := ht.1.trans_lt ht.2
  have h₂ : 0 ≤ t*R₁ T l 0 := by
    rw [R₁,R,sub_zero]
    exact mul_nonneg ht.1 (by positivity)
  intro p q
  have hd := rpow_nonneg (td_nonneg p q) α
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg (exp_pos _).le zero_le_two) hd) fun v => ?_
  rw [h.deformation_sub ht]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (accel_R hl hk ht hdf p q v)).trans ?_)
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((DV X 0 p - DV X 0 q).le_of_opNorm_le (hv p q) v) ht.1) le_rfl).trans ?_
  rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht.2.le hC]) hd) (norm_nonneg _)

theorem rough_holder (h : SmoothSheet K φ X (Ico 0 T)) (hT : 0 < T) (hα : α ≤ 1)
    (hdf : ∀ s ∈ Ico 0 T, ∀ l : ℝ, 1 ≤ l → HolderBound (A X s) α (R T l s) →
      HolderBound (accelDeriv K X s) α (k*l*(T-s)^(-(16:ℝ)/5)*R T l s)) :
    ∃ l : ℝ, 1 ≤ l ∧ ∀ s ∈ Ico 0 T, HolderBound (A X s) α (R T l s) := by
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  have hv := (h.2.1 0 h0).2.1.derivative
  obtain ⟨C,hC,hC'⟩ := smooth_holder hv ((slice_smooth h.2.2.2.1 h0).fderiv_right
    (m := ∞) (by simp))
  let L := max 1 (max (6*k) (2*T*C/T^(-(3:ℝ)/5)))
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L,hL,fun t ht => R_close ht (zero_le_one.trans hL) (h.local_holder ht hα) ?_⟩
  intro l hl hh s hs
  obtain ⟨hl₁,hk,hl₀⟩ := (show 1 ≤ l ∧ 6*k ≤ l ∧ 2*T*C/T^(-(3:ℝ)/5) ≤ l by
    simpa only [L,max_le_iff] using hl)
  have hs' : s ∈ Ico 0 T := Icc_subset_Ico_right ht.2 hs
  refine improve_R h (zero_le_one.trans hl₁) hk hC
    (by
      rw [R,sub_zero]
      exact ((div_le_iff₀ (rpow_pos_of_pos hT _)).mp hl₀).trans
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))) hs' (hC' α hα) ?_
  intro r hr
  exact hdf r (Ico_subset_Ico_right hs'.2.le hr) l hl₁ (hh r ⟨hr.1,hr.2.le.trans hs.2⟩)

theorem uniform_deformation (h : SmoothSheet K φ X (Ico 0 T)) (hT : 0 < T)
    (hC : 0 ≤ C)
    (hdf : ∀ s ∈ Ico 0 T, ∀ p, ‖accelDeriv K X s p‖ ≤ C*(T-s)^(-(79:ℝ)/40)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Ico 0 T, ∀ q, ‖A X s q‖ ≤ M := by
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  obtain ⟨B,hB⟩ := (h.2.1 0 h0).2.1.derivative.bounded
    ((slice_smooth h.2.2.2.1 h0).continuous_fderiv (by simp))
  have hb := (norm_nonneg _).trans (hB 0)
  let w := fun s => C*(T-s)^(-(39:ℝ)/40)
  have hi : IntegrableOn w (Ico 0 T) :=
    (time_power hT (a := -(39:ℝ)/40) (by norm_num)).const_mul C
  have hp (s) (hs : s ∈ Ico 0 T) : 0 ≤ w s := mul_nonneg hC
    (rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
  have hnn : 0 ≤ ∫ s in Ico 0 T, w s := setIntegral_nonneg measurableSet_Ico hp
  have hpos : 0 < 1+T*B+∫ s in Ico 0 T, w s := by positivity
  refine ⟨_,hpos,fun t ht p => ContinuousLinearMap.opNorm_le_of_unit_norm hpos.le ?_⟩
  intro v hv
  have hsub : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht.2.le
  have hIt : ‖∫ s in Ico 0 t, (t-s) • accelDeriv K X s p v‖ ≤ ∫ s in Ico 0 T, w s := by
    refine le_trans (norm_integral_le_of_norm_le (hi.mono_set hsub) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      have hτ := sub_pos.mpr (hsub hs).2
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
      have hd := (accelDeriv K X s p).le_of_opNorm_le (hdf s (hsub hs) p) v
      rw [hv,mul_one] at hd
      refine (mul_le_mul (sub_le_sub_right ht.2.le s) hd (norm_nonneg _) hτ.le).trans_eq ?_
      unfold w
      rw [mul_comm (T-s),mul_assoc,← Real.rpow_add_one hτ.ne']
      norm_num
    · exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ico).mono hp) (ae_of_all _ hsub)
  rw [h.deformation ht]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hIt)
  rw [hv,norm_smul,Real.norm_of_nonneg ht.1]
  have hs := (DV X 0 p).le_of_opNorm_le (hB p) v
  rw [hv,mul_one] at hs
  exact add_le_add le_rfl (mul_le_mul ht.2.le hs (norm_nonneg _) hT.le)

end ColdSheet.Three.BeforeTime
