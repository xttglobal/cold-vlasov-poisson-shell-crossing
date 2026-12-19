/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.SoftTensor
import ColdSheet.Three.Kernel.Bounds
import ColdSheet.Three.Kernel.ByParts

/-! # The Eulerian Hessian is a negative orthogonal projection

A smooth periodic vector field with divergence one minus a bump has
directional derivative orthogonal to gradients after adding the bump
times that direction. This applies separately at every centre and scale.
-/
noncomputable section
open MeasureTheory Filter Set Function
open scoped ContDiff RealInnerProductSpace
namespace ColdSheet.Three.Weak
open Geometry

variable {K G : Field} {Γ χ ψ d : Potential} {r : ℝ}

private lemma div_test (hp : Periodic3 G) (hc : ContDiff ℝ ∞ G)
    (hq : Periodic3 ψ) (hd : ContDiff ℝ ∞ ψ) :
    (∫ z, fderiv ℝ ψ z (G z) ∂dq) =
    -∫ z, ψ z * (coords (fderiv ℝ G z)).trace ∂dq := by
  let g := fun (i : Fin 3) (z : E) => G z i
  have hgp (i) : Periodic3 (g i) := fun x y h => by simp only [g,hp _ _ h]
  have hgc (i) : ContDiff ℝ ∞ (g i) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp hc
  have hg (i : Fin 3) (z) : Kernel.D i (g i) z = coords (fderiv ℝ G z) i i := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    change fderiv ℝ (P ∘ G) z (axes i) = _
    rw [(P.hasFDerivAt.comp z (hc.differentiable (by simp) z).hasFDerivAt).fderiv,coords_apply]
    rfl
  have he (z : E) : fderiv ℝ ψ z (G z) = ∑ i, g i z * Kernel.D i ψ z := by
    have hz : (∑ i, G z i • axes i) = G z := axes.sum_repr _
    conv_lhs => rw [← hz,map_sum]
    simp only [g, Kernel.D,map_smul,smul_eq_mul]
  simp_rw [he,Matrix.trace,Matrix.diag_apply,Finset.mul_sum,← hg]
  erw [integral_finsetSum _ (fun i _ => integrable_dq_cont
    ((hgc i).continuous.mul (Kernel.D_smooth hd i).continuous)),
    integral_finsetSum _ (fun i _ => integrable_dq_cont
      (hd.continuous.mul (Kernel.D_smooth (hgc i) i).continuous))]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Pi.mul_apply,mul_comm (Kernel.D i (g i) _)] using
    Kernel.periodic_parts (hgp i) (hgc i) hq hd i

lemma projected_test (hp : Periodic3 G) (hc : ContDiff ℝ ∞ G)
    (hq : Periodic3 ψ) (hd : ContDiff ℝ ∞ ψ)
    (ht : ∀ z, (coords (fderiv ℝ G z)).trace = 1 - d z) (v : E) :
    (∫ z, fderiv ℝ ψ z (fderiv ℝ G z v + d z • v) ∂dq) = 0 := by
  let ψv := fun z => fderiv ℝ ψ z v
  let F := fun z => fderiv ℝ ψ z (G z)
  have hd' := hd.fderiv_right (m := ∞) (by simp)
  have hv : ContDiff ℝ ∞ ψv := hd'.clm_apply contDiff_const
  have hF : ContDiff ℝ ∞ F := hd'.clm_apply hc
  have hpv : Periodic3 ψv := fun x y h => by simp only [ψv,hq.derivative _ _ h]
  have hpF : Periodic3 F := fun x y h => by simp only [F,hq.derivative _ _ h,hp _ _ h]
  have he (z) : fderiv ℝ F z v = fderiv ℝ ψv z (G z) + fderiv ℝ ψ z (fderiv ℝ G z v) := by
    have hh := (hd'.differentiable (by simp) z).hasFDerivAt
    have he₁ : fderiv ℝ F z = _ := (hh.clm_apply (hc.differentiable (by simp) z).hasFDerivAt).fderiv
    have he₂ : fderiv ℝ ψv z = _ := (hh.clm_apply (hasFDerivAt_const v z)).fderiv
    rw [he₁,he₂]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      zero_apply,map_zero,zero_add,
      (contDiffAt_infty.mp hd.contDiffAt 2).isSymmSndFDerivAt (by simp) v (G z)]
    exact add_comm _ _
  have hcalc (z) : fderiv ℝ ψ z (fderiv ℝ G z v + d z • v) =
      fderiv ℝ F z v + ψv z -
        (fderiv ℝ ψv z (G z) + ψv z * (coords (fderiv ℝ G z)).trace) := by
    rw [he,ht,map_add,map_smul,smul_eq_mul]
    unfold ψv
    ring
  have hcont := hc.continuous_fderiv (by simp)
  have htr : Continuous (fun z => (coords (fderiv ℝ G z)).trace) := by
    simp_rw [← trace_coords]
    exact tr.continuous.comp hcont
  have hi := integrable_dq_cont ((hv.continuous_fderiv (by simp)).clm_apply hc.continuous)
  have hj := integrable_dq_cont (hv.continuous.mul htr)
  have hk := integrable_dq_cont ((hF.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
  have hl := integrable_dq_cont hv.continuous
  simp_rw [hcalc]
  erw [integral_sub (hk.add hl) (hi.add hj), integral_add hk hl,integral_add hi hj,
    integral_direction_dq hpF hF,div_test hp hc hpv hv,neg_add_cancel,sub_zero,zero_add]
  exact integral_direction_dq hq hd v

lemma soft_orthogonal (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hr : r ∈ Ioo (0:ℝ) (1/4)) {l : ℝ} (hl : l ∈ Ioo (0:ℝ) (1/4)) (x y u v : E) :
    (∫ z, ⟪fderiv ℝ (softened K χ r) (z-x) u,
      fderiv ℝ (softened K χ l) (z-y) v + bump χ l (z-y) • v⟫ ∂dq) = 0 := by
  have hs := (softBounds hg hχ).1
  have hp (a) (ha : 0 < a) : Periodic3 (softened K χ a) := by
    rw [Kernel.avg_pos ha]
    exact Kernel.periodic_avg hg.2.1 _ _
  let G : Field := fun z => softened K χ l (z-y)
  let ψ : Potential := fun z => ⟪u,softened K χ r (z-x)⟫
  have hGc : ContDiff ℝ ∞ G := (hs l hl.1).comp (contDiff_id.sub contDiff_const)
  have hψ : ContDiff ℝ ∞ ψ := (innerSL ℝ u).contDiff.comp
    ((hs r hr.1).comp (contDiff_id.sub contDiff_const))
  have hGp : Periodic3 G := fun p q h =>
    hp l hl.1 _ _ (by rw [proj_sub,proj_sub,h])
  have hψp : Periodic3 ψ := fun p q h => congrArg (inner ℝ u)
    (hp r hr.1 (p-x) (q-x) (by rw [proj_sub,proj_sub,h]))
  have hd (z : E) : fderiv ℝ G z = fderiv ℝ (softened K χ l) (z-y) :=
    ((hasFDerivAt_comp_sub y).mpr ((hs l hl.1).differentiable (by simp) (z-y)).hasFDerivAt).fderiv
  have ht (z) : (coords (fderiv ℝ G z)).trace = 1 - bump χ l (z-y) := by
    rw [hd,soft_convolution hg hχ hl, convolution_trace hg (show Periodic3 (bump χ l) from Kernel.periodic_per _)
      (bump_smooth hχ hl), bump_mass hχ hl]
  have hψd (z w : E) : fderiv ℝ ψ z w = ⟪fderiv ℝ (softened K χ r) (z-x) u,w⟫ := by
    have ha := (hasFDerivAt_comp_sub x).mpr
      ((hs r hr.1).differentiable (by simp) (z-x)).hasFDerivAt
    have he : fderiv ℝ ψ z = _ := ((innerSL ℝ u).hasFDerivAt.comp z ha).fderiv
    rw [he,ContinuousLinearMap.comp_apply]
    change ⟪u, fderiv ℝ (softened K χ r) (z-x) w⟫ = _
    have hsym := dual_of_coords (convolution_symmetric hg (show Periodic3 (bump χ r) from Kernel.periodic_per _)
      (bump_smooth hχ hr) (z-x))
    rw [← soft_convolution hg hχ hr] at hsym
    exact (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ (softened K χ r) (z-x)) w u).symm.trans
      (congrArg (fun L : Mat => ⟪L u,w⟫) hsym.symm)
  have hh := projected_test hGp hGc hψp hψ ht v
  simp_rw [hd,hψd] at hh
  exact hh

end ColdSheet.Three.Weak
