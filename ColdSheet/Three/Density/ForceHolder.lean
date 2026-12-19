/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.ConvolutionBracket
import ColdSheet.Three.Density.FluxCost
import ColdSheet.Three.Before.Flux

/-! # Hölder estimate on the derivative of the Lagrangian force

The three transported components of a constant label direction have
zero total divergence. Their commutators therefore sum to minus the
derivative that needs estimating. Only the small Hölder power of the
inverse Lipschitz constant is lost. -/
noncomputable section
open Set Real ColdSheet.Three.BeforeTime
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {Γ : Potential} {K Y : Field} {U H M D l α : ℝ}

def transport (Y : Field) (v : E) (i : Fin 3) : Potential :=
  fun x => (fderiv ℝ Y (Function.invFun Y x) v) i

def fluxBracket (K Y : Field) (v : E) (i : Fin 3) : E → Mat :=
  bracket (convolution K (rho Y * transport Y v i)) (convolution K (rho Y)) (transport Y v i)

lemma sum_bracket (hg : IsGreen Γ K) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < jac Y q) (v q : E) :
    ∑ i, fluxBracket K Y v i (Y q) (axes i) = - fderiv ℝ (F K Y) q v := by
  have hb := hy.bijective hc hp
  have h1 := convolution_hasFDeriv hg (hy.rho_periodic hb) (rho_smooth hc hp hb) (Y q)
  rw [force_convolution hg hy hc hp hb,fderiv_comp q h1.differentiableAt
    (hc.differentiable (by simp) _),ContinuousLinearMap.comp_apply]
  have hh : ∑ i, fderiv ℝ (convolution K (rho Y * transport Y v i)) (Y q) (axes i) = 0 :=
    flux_cancel hg hy hc hp v (Y q)
  simp only [fluxBracket,bracket,sub_apply,smul_apply,Finset.sum_sub_distrib,hh,zero_sub]
  have he : ∑ i, transport Y v i (Y q) • axes i = fderiv ℝ Y q v := by
    simp only [transport,Function.leftInverse_invFun hb.1 q]
    exact axes.sum_repr _
  rw [← he,map_sum]
  simp only [map_smul]

lemma transport_est (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hb : Function.Bijective Y)
    (hp : ∀ q, 0 < jac Y q) (hα : 0 < α) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hh : HolderBound (fderiv ℝ Y) α H)
    (hd : ∀ x y, td (Function.invFun Y x) (Function.invFun Y y) ≤ D * td x y)
    (v : E) (hv : ‖v‖ = 1) (i : Fin 3) :
    Periodic3 (transport Y v i) ∧ ContDiff ℝ ∞ (transport Y v i) ∧
      HolderBound (transport Y v i) α (H*D^α) := by
  refine ⟨?_,?_,?_⟩
  · intro x y he
    exact congrArg (fun L : Mat => L v i) (hy.periodic_deriv _ _ ((hy.inv hb).proj_eq he))
  · let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact p.contDiff.comp (((hc.fderiv_right (m := ∞) (by simp)).comp
      (smooth_inverse hc hp hb)).clm_apply contDiff_const)
  · intro x y
    let L := fderiv ℝ Y (Function.invFun Y x) - fderiv ℝ Y (Function.invFun Y y)
    have h := (PiLp.norm_apply_le (L v) i).trans (L.le_of_opNorm_le (hh _ _) v)
    rw [hv,mul_one] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (rpow_le_rpow
      (td_nonneg _ _) (hd x y) hα.le) hH).trans_eq ?_)
    rw [mul_rpow hD (td_nonneg _ _),mul_assoc]

lemma sum_bound (hg : IsGreen Γ K) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < jac Y q) (hα : 0 < α) (hM : 0 < M) (hU : 0 ≤ U)
    (hm : ∀ q, ‖fderiv ℝ Y q‖ ≤ M)
    (hb : ∀ v, ‖v‖ = 1 → ∀ i, HolderBound (fluxBracket K Y v i) α U) :
    HolderBound (fderiv ℝ (F K Y)) α (3 * U * M^α) := by
  have htd := Geometry.lift_td_lip hy (C := M) (lip_sub (hc.differentiable (by simp)) hm)
  intro p q
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · exact mul_nonneg (by positivity) (rpow_nonneg (td_nonneg _ _) _)
  intro v hv
  have ha : td (Y p) (Y q)^α ≤ M^α * td p q ^ α := by
    rw [← mul_rpow hM.le (td_nonneg _ _)]
    exact rpow_le_rpow (td_nonneg _ _) (htd _ _) hα.le
  rw [sub_apply,← norm_neg,neg_sub',← sum_bracket hg hy hc hp,← sum_bracket hg hy hc hp,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : Fin 3) :
      ‖fluxBracket K Y v i (Y p) (axes i) - fluxBracket K Y v i (Y q) (axes i)‖ ≤
        U * (M^α * td p q ^ α) := by
    rw [← sub_apply]
    have h := ContinuousLinearMap.le_of_opNorm_le _ (hb v hv i (Y p) (Y q)) (axes i)
    rw [axes.norm_eq_one,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left ha hU)
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq (by simp; ring)

theorem force_holder (hg : IsGreen Γ K) (hM : 0 < M) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H l : ℝ), exp 1 ≤ H → 0 < l → ∀ Y : Field, Lift Y →
      ContDiff ℝ ∞ Y → (∀ q, ‖fderiv ℝ Y q‖ ≤ M ∧ l ≤ jac Y q) →
      HolderBound (fderiv ℝ Y) α H →
      HolderBound (fderiv ℝ (F K Y)) α (C * H * log H * (1+|log l|) * l^(-1-α)) := by
  obtain ⟨B,hB,ht⟩ := tidal_cost hg hM hα
  obtain ⟨C,hC,hb⟩ := convolution_bracket hg hα
  obtain ⟨D,hD,hd⟩ := min_quadratic
  refine ⟨6*C*B*(D*M^2)^α*M^α,by positivity,?_⟩
  intro H l hH hl Y hy hc hm hh
  have hp (q) := hl.trans_le (hm q).2
  have hbij := hy.bijective hc hp
  have hH' := (exp_pos _).trans_le hH
  have hm' (q) := (hm q).1
  have hlow := inverse_lip hy hc hbij hD hM hl hm' (fun q => (hm q).2) (hd M hM)
  let U := B*l⁻¹*log H*(1+|log l|)
  have hu (z) : l⁻¹ + ‖fderiv ℝ (convolution K (rho Y)) z‖ ≤ U := ht H l hH hl Y hy hc hm hh z
  have hle : l⁻¹ ≤ U := (le_add_of_nonneg_right (norm_nonneg _)).trans (hu 0)
  have hu' (z) := (le_add_of_nonneg_left (inv_pos.mpr hl).le).trans (hu z)
  have hU := (inv_pos.mpr hl).le.trans hle
  have hρ (z) : ‖rho Y z‖ ≤ U := by
    rw [rho,Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
    exact (inv_anti₀ hl (hm _).2).trans hle
  have he : 6*C*B*(D*M^2)^α*M^α * H * log H * (1+|log l|) * l^(-1-α) =
      3*(C*(U+U)*(H*(D*M^2/l)^α))*M^α := by
    unfold U
    rw [rpow_sub hl,rpow_neg hl.le,rpow_one,div_rpow (by positivity) hl.le]
    ring
  rw [he]
  refine sum_bound hg hy hc hp hα.1 hM (by positivity) hm' ?_
  intro v hv i
  obtain ⟨hp',hc',hh'⟩ := transport_est hy hc hbij hp hα.1 (by positivity) hH'.le hh hlow v hv i
  exact hb _ _ (hy.rho_periodic hbij) (rho_smooth hc hp hbij) hp' hc' _ _ _
    hU hU (by positivity) hρ hu' hh'

end ColdSheet.Three.Density
