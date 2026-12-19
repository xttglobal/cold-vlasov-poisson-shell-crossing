/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Anchor

/-! # Hölder density of a bounded deformation

Normalize the deformation to the unit ball before using the determinant
Lipschitz and rank-one correction bounds. This retains the quadratic
dependence of both constants on the operator norm. -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.BeforeTime
variable {M α l H C D : ℝ} {Y : Field}

private lemma jac_scale (L : Mat) (a : ℝ) :
    Geometry.jac (a • L) = a ^ 3 * Geometry.jac L := by
  change (a • L.toLinearMap).det = _
  rw [LinearMap.det_smul,show Module.finrank ℝ E = 3 by simp [E]]
  rfl

private lemma unit_scale (hM : 0 < M) {L : Mat} (h : ‖L‖ ≤ M) :
    ‖M⁻¹ • L‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hM.le),inv_mul_le_iff₀ hM,mul_one]
  exact h

theorem det_quadratic : ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ L R : Mat, ‖L‖ ≤ M → ‖R‖ ≤ M →
    |Geometry.jac L - Geometry.jac R| ≤ C*M^2*‖L-R‖ := by
  obtain ⟨C,hC,hb⟩ := Geometry.jac_lip 1
  refine ⟨C,hC,fun M hM L R hL hR => ?_⟩
  have h := hb _ _ (unit_scale hM hL) (unit_scale hM hR)
  rw [jac_scale,jac_scale,← mul_sub,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hM) _),
    (smul_sub M⁻¹ L R).symm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hM.le)] at h
  field_simp at h
  exact h.trans_eq (by ring)

theorem min_quadratic : ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 0 < M → ∀ L : Mat, ‖L‖ ≤ M →
    ∀ v, Geometry.jac L * ‖v‖ ≤ D*M^2*‖L v‖ := by
  obtain ⟨D,hD,hb⟩ := Geometry.det_lower_uniform 1 zero_le_one
  refine ⟨D,hD,fun M hM L hL v => ?_⟩
  have h := hb _ (unit_scale hM hL) v
  rw [jac_scale,smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hM.le)] at h
  field_simp at h
  exact h.trans_eq (by ring)

lemma inverse_lip (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hb : Function.Bijective Y)
    (hD : 0 < D) (hM : 0 < M) (hl : 0 < l) (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M)
    (hj : ∀ q, l ≤ jac Y q)
    (hd : ∀ L : Mat, ‖L‖ ≤ M → ∀ v, Geometry.jac L * ‖v‖ ≤ D*M^2*‖L v‖)
    (x z : E) :
    td (Function.invFun Y x) (Function.invFun Y z) ≤ (D*M^2/l)*td x z := by
  have hpos : 0 < D*M^2 := mul_pos hD (pow_pos hM _)
  have h := Geometry.lift_lower hy (hc.of_le (by simp)) (fun p => (hl.trans_le (hj p)).ne')
    (div_pos hl hpos) (by
      intro p v
      rw [div_mul_eq_mul_div,div_le_iff₀ hpos,mul_comm _ (D*M^2)]
      exact (mul_le_mul_of_nonneg_right (hj p) (norm_nonneg _)).trans (hd _ (hm p) v))
  apply Geometry.lift_td_lip (hy.inv hb) _ x z
  intro p q
  have he := h (Function.invFun Y p) (Function.invFun Y q)
  rw [Function.rightInverse_invFun hb.2,Function.rightInverse_invFun hb.2,
    div_mul_eq_mul_div,div_le_iff₀ hpos] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm _ l,mul_comm (D*M^2)]
  exact he

theorem rho_holder (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hb : Function.Bijective Y)
    (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hl : 0 < l) (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M) (hj : ∀ q, l ≤ jac Y q)
    (hd : ∀ L : Mat, ‖L‖ ≤ M → ∀ v, Geometry.jac L * ‖v‖ ≤ D*M^2*‖L v‖)
    (hjc : ∀ L R : Mat, ‖L‖ ≤ M → ‖R‖ ≤ M →
      |Geometry.jac L - Geometry.jac R| ≤ C*M^2*‖L-R‖)
    (hh : HolderBound (fderiv ℝ Y) α H) :
    HolderBound (rho Y) α (C*M^2/l^2 * (D*M^2/l)^α * H) := by
  intro x z
  let p := Function.invFun Y x
  let q := Function.invFun Y z
  have hp := hl.trans_le (hj p)
  have hq := hl.trans_le (hj q)
  have he := inverse_lip hy hc hb hD hM hl hm hj hd x z
  have hd' : td p q ^ α ≤ (D*M^2/l)^α * td x z ^ α := by
    rw [← Real.mul_rpow (by positivity) (td_nonneg _ _)]
    exact rpow_le_rpow (td_nonneg _ _) he hα
  have hm' : |jac Y p - jac Y q| ≤ C*M^2 * (H * ((D*M^2/l)^α * td x z ^ α)) :=
    (hjc _ _ (hm p) (hm q)).trans (mul_le_mul_of_nonneg_left
      ((hh p q).trans (mul_le_mul_of_nonneg_left hd' hH)) (by positivity))
  change ‖(jac Y p)⁻¹ - (jac Y q)⁻¹‖ ≤ _
  rw [Real.norm_eq_abs,inv_sub_inv hp.ne' hq.ne',abs_div,abs_sub_comm,abs_of_pos (mul_pos hp hq)]
  have hb' : l^2 ≤ jac Y p * jac Y q := by
    rw [sq]
    exact mul_le_mul (hj _) (hj _) hl.le hp.le
  exact (div_le_div₀ ((abs_nonneg _).trans hm') hm' (pow_pos hl _) hb').trans_eq (by ring)

end ColdSheet.Three.BeforeTime
