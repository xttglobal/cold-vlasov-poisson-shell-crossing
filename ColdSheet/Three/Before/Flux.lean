/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Quadrature
import ColdSheet.Three.Before.Compare

/-! # Divergence of a transported constant vector

Test the weak divergence against the smooth divergence itself. This
avoids differentiating the cofactor formula in coordinates. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace ColdSheet.Three
variable {Γ : Potential} {K Y : Field}

private lemma div_test (f : Fin 3 → Potential) (hp : ∀ i, Periodic3 (f i))
    (hc : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ ψ : Potential, Periodic3 ψ → ContDiff ℝ ∞ ψ →
      (∫ z, ∑ i, f i z * fderiv ℝ ψ z (axes i) ∂dq) = 0) (x : E) :
    ∑ i, fderiv ℝ (f i) x (axes i) = 0 := by
  let D := fun z => ∑ i, fderiv ℝ (f i) z (axes i)
  have hd : ContDiff ℝ ∞ D := ContDiff.sum (f := fun i z => fderiv ℝ (f i) z (axes i))
    fun i _ => ((hc i).fderiv_right (by simp)).clm_apply contDiff_const
  have hp' : Periodic3 D := by
    intro a b he
    exact Finset.sum_congr rfl fun i _ => congrArg (fun g : E →L[ℝ] ℝ => g (axes i))
      ((hp i).derivative _ _ he)
  let F := fun i => (f i) * D
  have hs (i) : ContDiff ℝ ∞ (F i) := (hc i).mul hd
  have hpF (i) : Periodic3 (F i) := fun p q he => by simp [F,hp i _ _ he,hp' _ _ he]
  have hsum : (∫ z, ∑ i, fderiv ℝ (F i) z (axes i) ∂dq) = 0 := by
    rw [integral_finsetSum _ (fun i _ => integrable_dq_cont
      (((hs i).continuous_fderiv (by simp)).clm_apply continuous_const))]
    exact Finset.sum_eq_zero fun i _ => integral_direction_dq (hpF i) (hs i) _
  have he (z) : (∑ i, fderiv ℝ (F i) z (axes i)) =
      (∑ i, f i z * fderiv ℝ D z (axes i)) + D z ^ 2 := by
    simp only [F,fun i => fderiv_mul ((hc i).differentiable (by simp) z)
      (hd.differentiable (by simp) z),add_apply,
      smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,sq]
    rfl
  simp_rw [he] at hsum
  have h₁ : Integrable (fun z => D z ^ 2) dq := integrable_dq_cont (hd.continuous.pow 2)
  have h₂ : Continuous (fun z => ∑ i, f i z * fderiv ℝ D z (axes i)) :=
    continuous_finsetSum _ fun i _ => (hc i).continuous.mul
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const)
  rw [integral_add (integrable_dq_cont h₂) h₁,h D hp' hd,zero_add] at hsum
  have hz := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (D z)) h₁).mp hsum
  have hD := hp'.zero_of_ae hd.continuous (hz.mono fun z h => sq_eq_zero_iff.mp h)
  exact congrFun hD x

theorem flux_cancel (hg : IsGreen Γ K) (hy : Lift Y) (hc : ContDiff ℝ ∞ Y)
    (hp : ∀ q, 0 < jac Y q) (v x : E) :
    ∑ i, fderiv ℝ (convolution K (fun z => rho Y z *
      (fderiv ℝ Y (Function.invFun Y z) v) i)) x (axes i) = 0 := by
  have hb := hy.bijective hc hp
  let W := fun z => fderiv ℝ Y (Function.invFun Y z) v
  let f := fun (i : Fin 3) z => rho Y z * W z i
  have hw : ContDiff ℝ ∞ W :=
    (((hc.fderiv_right (m := ∞) (by simp)).comp (smooth_inverse hc hp hb))).clm_apply contDiff_const
  have hw' : Periodic3 W := fun p q he => congrArg (fun L : Mat => L v)
    (hy.periodic_deriv _ _ ((hy.inv hb).proj_eq he))
  have hfc (i) : ContDiff ℝ ∞ (f i) := by
    let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact (rho_smooth hc hp hb).mul (p.contDiff.comp hw)
  have hfp (i) : Periodic3 (f i) := fun p q he => by
    simp only [f,hy.rho_periodic hb _ _ he,hw' _ _ he]
  have hdiv (z) : ∑ i, fderiv ℝ (f i) z (axes i) = 0 := by
    refine div_test f hfp hfc ?_ z
    intro ψ hψ hψc
    have hψ' : Periodic3 (ψ ∘ Y) := fun p q he => hψ _ _ (hy.proj_eq he)
    let g := fun p => fderiv ℝ ψ p (W p)
    have hgp : Periodic3 g := fun p q he => by
      simp only [g,hψ.derivative _ _ he,hw' _ _ he]
    have he (p) : ∑ i, f i p * fderiv ℝ ψ p (axes i) = rho Y p • g p := by
      have hw0 : ∑ i, W p i • axes i = W p := axes.sum_repr _
      unfold g
      conv_rhs => rw [← hw0,map_sum]
      simp only [f,smul_eq_mul,map_smul,Finset.mul_sum,mul_assoc]
    simp_rw [he]
    rw [← integral_rho hy (hc.differentiable (by simp)) hb hp hgp]
    have he' (q) : g (Y q) = fderiv ℝ (ψ ∘ Y) q v := by
      rw [fderiv_comp q (hψc.differentiable (by simp) _) (hc.differentiable (by simp) _)]
      simp only [g,W,Function.leftInverse_invFun hb.1 q,ContinuousLinearMap.comp_apply]
    simp_rw [he']
    exact integral_direction_dq hψ' (hψc.comp hc) _
  change (∑ i, fderiv ℝ (convolution K (f i)) x (axes i)) = 0
  ext j
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  change p (∑ i, fderiv ℝ (convolution K (f i)) x (axes i)) = p 0
  rw [map_sum,map_zero]
  have he (i) : p (fderiv ℝ (convolution K (f i)) x (axes i)) =
      ∫ z, K z j * fderiv ℝ (f i) (x-z) (axes i) ∂dq := by
    rw [← (derivativeKernel_entry hg (hfp i) (hfc i) x j i).2,coords_apply]
    rfl
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => (derivativeKernel_entry hg (hfp i) (hfc i) x j i).1)]
  simp only [← Finset.mul_sum,hdiv,mul_zero,integral_zero]

end ColdSheet.Three
