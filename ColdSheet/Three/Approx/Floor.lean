/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Frame
import ColdSheet.Three.Before.DensityHolder
import ColdSheet.Three.Before.Collapse

/-! # A three-halves Jacobian floor from bounded inverse energy
On the second half of each remaining interval find a time with small
inverse norm. Forward propagation of the determinant transfers the resulting
lower bound back to the prescribed time. -/
noncomputable section
open Set MeasureTheory Real ColdSheet.Three.BeforeTime
open scoped RealInnerProductSpace
namespace ColdSheet.Three.Approx
variable {Γ φ : Potential} {K : Field} {X : Sheet} {t T M : ℝ}

def energy (X : Sheet) (q : E) (s : ℝ) : ℝ := ∑ i, ‖waveNormal X i s q‖^2

lemma small_energy (hx : Classical K φ X (Ico 0 T)) (q : E) (ht : t ∈ Ico 0 T)
    (hb : ∀ u ∈ Ico 0 T, (∫ s in Ico 0 u, energy X q s) ≤ M) :
    ∃ s ∈ Ico t T, energy X q s ≤ (2*M)/(T-t) := by
  let b := (t+T)/2
  have htb : t ≤ b := by unfold b; linarith only [ht.2]
  have hbt : b < T := by unfold b; linarith only [ht.2]
  have hsub : Icc 0 b ⊆ Ico 0 T := Icc_subset_Ico_right hbt
  have hts : Icc t b ⊆ Icc 0 b := Icc_subset_Icc_left ht.1
  have hc : ContinuousOn (energy X q) (Icc 0 b) :=
    continuousOn_finsetSum _ fun i _ =>
      ((cont_time (normal_smooth hx i).continuousOn q).norm.pow 2).mono hsub
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr htb) (hc.mono hts)
  refine ⟨s,⟨hs.1,hs.2.trans_lt hbt⟩,(le_div_iff₀ (sub_pos.mpr ht.2)).mpr ?_⟩
  have h₁ : (∫ _ in Icc t b, energy X q s) ≤ ∫ u in Icc t b, energy X q u :=
    setIntegral_mono_on continuousOn_const.integrableOn_Icc
      ((hc.mono hts).integrableOn_Icc) measurableSet_Icc (fun _ hu => hm hu)
  have h₂ : (∫ u in Icc t b, energy X q u) ≤ ∫ u in Icc 0 b, energy X q u :=
    setIntegral_mono_set hc.integrableOn_Icc
      (Filter.Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Filter.Eventually.of_forall hts)
  have h := hb b ⟨ht.1.trans htb,hbt⟩
  rw [restrict_Ico_eq_restrict_Icc] at h
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le htb] at h₁
  unfold b at h₁ h₂ h
  linarith only [h₁,h₂,h]

lemma inverse_energy (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T) (q : E) :
    ‖Ring.inverse (A X t q)‖ ≤ √(energy X q t) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _)
  intro v hv
  apply le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : Ring.inverse (A X t q) v i = ⟪waveNormal X i t q,v⟫ := by
    rw [← normal_pair hx ht,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (hx.A_unit ht q)]
    rfl
  rw [he,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq
    (by rw [hv,mul_one])) 2

lemma jac_inverse (L : Mat) (hl : IsUnit L) :
    Geometry.jac L * Geometry.jac (Ring.inverse L) = 1 := by
  have he : (L.comp (Ring.inverse L)).toLinearMap = LinearMap.id := by
    exact congrArg (fun B : Mat => B.toLinearMap) (Ring.mul_inverse_cancel _ hl)
  unfold Geometry.jac
  rw [← LinearMap.det_comp]
  exact (congrArg LinearMap.det he).trans LinearMap.det_id

lemma inverse_floor :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Mat) (R : ℝ), IsUnit L → 0 < Geometry.jac L →
      0 < R → ‖Ring.inverse L‖ ≤ √R → 1 ≤ Geometry.jac L * (C * R^((3:ℝ)/2)) := by
  obtain ⟨C,hC,hc⟩ := det_quadratic
  refine ⟨C,hC,fun L R hu hp hr hb => ?_⟩
  have h := hc _ (sqrt_pos.mpr hr) (Ring.inverse L) 0 hb (by simpa using sqrt_nonneg R)
  have h0 : Geometry.jac 0 = 0 := by
    change LinearMap.det (0 : E →ₗ[ℝ] E) = 0
    exact LinearMap.det_zero' axes.toBasis
  rw [h0,sub_zero,sub_zero,sq_sqrt hr.le] at h
  refine (jac_inverse L hu).symm.le.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  refine (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ C*R)).trans_eq ?_))
  rw [mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_one_add' hr.le (by positivity)]
  norm_num

theorem jacobian_floor (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 T))
    (hM : 0 < M) (hb : ∀ q, ∀ u ∈ Ico 0 T, (∫ s in Ico 0 u, energy X q s) ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c*(T-t)^((3:ℝ)/2) ≤ J X t q := by
  obtain ⟨C,hC,hc⟩ := inverse_floor
  obtain ⟨Θ,hΘ⟩ := lap_bound hφ.1.1 hφ.1.2.1
  refine ⟨(exp (|Θ+T| * T)*C*(2*M)^((3:ℝ)/2))⁻¹,by positivity,fun t ht q => ?_⟩
  have hτ := sub_pos.mpr ht.2
  obtain ⟨s,hs,he⟩ := small_energy hx q ht (hb q)
  have hs' : s ∈ Ico 0 T := ⟨ht.1.trans hs.1,hs.2⟩
  have hi : 1 ≤ J X s q * (C * ((2*M)/(T-t))^((3:ℝ)/2)) :=
    hc _ _ (hx.A_unit hs' q) (hx.2 _ hs' q) (by positivity)
      ((inverse_energy hx hs' q).trans (sqrt_le_sqrt he))
  obtain ⟨H,h⟩ := hx.labelFlow hφ.1.2.1 (tidalIdentity hg) q
  have hθ : (vPath X q 0).trace ≤ Θ := by rw [initial_vPath hx.1.1]; exact hΘ q
  have hp := propagate_det h hθ ht.1 hs.1 hs.2
  rw [aPath_det,aPath_det] at hp
  have hle := hi.trans (mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ C * ((2*M)/(T-t))^((3:ℝ)/2)))
  rw [div_rpow (by positivity) hτ.le] at hle
  rw [inv_mul_le_iff₀ (by positivity)]
  field_simp at hle
  rw [mul_comm |Θ + T| T]
  linarith only [hle]

end ColdSheet.Three.Approx
