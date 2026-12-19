/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Waves
import ColdSheet.Three.Before.DensityHolder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A compressed label from a rank-one wave

Move at most half a period to reach the phase −1. Test the deformed
matrix on the amplitude vector itself. This removes the need for the
rank-one determinant expansion and its time derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace ColdSheet.Three.Density

variable {C M D L η : ℝ} {l : ℕ} {i : Fin 3}

theorem phase_label (hl : 0 < l) (p : E) (i : Fin 3) :
    ∃ q : E, ‖p-q‖ ≤ 1/l ∧ cos (freq l * q i) = -1 := by
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  let a := (l:ℝ) * p i
  let x := ((⌊a⌋:ℝ) + 1/2 - a) / l
  let e : E := EuclideanSpace.single i (1:ℝ)
  refine ⟨p + x • e,?_,?_⟩
  · have he : ‖e‖ = 1 := by simp [e]
    rw [norm_sub_rev,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
      show |x| = _ from abs_div _ _,abs_of_pos hp]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) hp.le
    · linarith only [Int.lt_floor_add_one a]
    · linarith only [Int.floor_le a]
  · have he : e i = 1 := by simp [e]
    rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,he,mul_one]
    have he' : freq l * (p i + x) = (⌊a⌋:ℝ)*(2*π)+π := by
      unfold freq x a
      field_simp
      ring
    rw [he',cos_int_mul_two_pi_add_pi]

lemma log_two_scale (C : ℝ) (he : 0 < η) :
    ∀ᶠ l : ℕ in atTop, 0 < l ∧ 0 < 1/(log l)^2 ∧ 1/(log l)^2 ≤ η ∧
      1/(log l)^2 ≤ 1/4 ∧ C*(1/l) ≤ 1/(log l)^2 := by
  have ht : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht
  have hsmall : Tendsto (fun l : ℕ => 1 / (log l)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hpow := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hm : Tendsto (fun l : ℕ => C*((log l)^2 / l)) atTop (𝓝 0) := by
    simpa only [rpow_two,rpow_one,Function.comp_def,mul_zero] using
      ((hpow.comp tendsto_natCast_atTop_atTop).const_mul C)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop 0),
    hsmall.eventually (ge_mem_nhds he), hsmall.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hm.eventually (ge_mem_nhds zero_lt_one)] with l hl hlog hu hu' hh
  have hp : 0 < (l:ℝ) := by exact_mod_cast hl
  refine ⟨hl,by positivity,hu,hu',?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos hlog)]
  refine le_trans (le_of_eq ?_) hh
  ring

lemma wave_norm (hC : 0 < C) (he : η ≤ 1) (a : ℝ) (ha : |a| ≤ 1)
    (L R : Mat) (w : E) (hL : ‖L‖ ≤ C) (hw : ‖w‖ ≤ C)
    (h : ∀ v : E, ‖L (v + (a * v i) • w) - R v‖ ≤ η * ‖v‖) :
    ‖R‖ ≤ 1+C*(1+C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hi : |a * v i| ≤ ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (PiLp.norm_apply_le v i)
  have h₁ := mul_le_mul hi hw (norm_nonneg _) (norm_nonneg _)
  rw [← Real.norm_eq_abs,← norm_smul] at h₁
  have h₂ := (L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le v _).trans (add_le_add le_rfl h₁)) hC.le)
  have hh := h v
  rw [norm_sub_rev] at hh
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add
    (hh.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) h₂).trans_eq (by ring))

theorem compress_wave (hC : 0 < C) (hD : 0 < D) (_hη : 0 < η) (he : η ≤ 1/4)
    (L R : Mat) (w : E) (hL : ‖L‖ ≤ C) (hw : |1-w i| ≤ 2*η)
    (h : ∀ v : E, ‖L (v + (-1 * v i) • w) - R v‖ ≤ η * ‖v‖)
    (hd : ∀ v, Geometry.jac R * ‖v‖ ≤ D * ‖R v‖) :
    Geometry.jac R ≤ D*(1+2*C)*η := by
  have hn : 0 < ‖w‖ := by
    have hwi := (abs_le.mp hw).2
    exact lt_of_lt_of_le (by linarith only [hwi,he] : 0 < w i)
      ((le_abs_self _).trans (PiLp.norm_apply_le w i))
  have hh := h w
  rw [show w + (-1 * w i) • w = (1-w i) • w by rw [sub_smul,one_smul,neg_one_mul,
    neg_smul,sub_eq_add_neg],norm_sub_rev] at hh
  have hl := L.le_of_opNorm_le hL ((1-w i) • w)
  rw [norm_smul,Real.norm_eq_abs] at hl
  have hb := hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hn.le) hC.le)
  apply (mul_le_mul_iff_left₀ hn).mp
  exact (hd w).trans ((mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add _ _).trans (add_le_add hh hb)) hD.le).trans_eq (by ring))

end ColdSheet.Three.Density
