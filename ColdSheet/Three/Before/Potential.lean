/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Matrix
import ColdSheet.Three.Before.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Initial compression

For a periodic test potential the mean Laplacian vanishes. If it is
nonnegative then its translates vanish almost everywhere. Testing the
Green identity on each translate shows the potential is constant. -/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff Matrix
namespace ColdSheet.Three

variable {φ : Potential}

lemma u₀_smooth (hc : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (u₀ φ) := by
  let e : E ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) := toDual ℝ E
  exact e.symm.toContinuousLinearEquiv.contDiff.comp (hc.fderiv_right (by simp))

lemma hess_entry (hc : ContDiff ℝ ∞ φ) (q : E) (i j : Fin 3) :
    coords (fderiv ℝ (u₀ φ) q) i j = fderiv ℝ (fderiv ℝ φ) q (axes j) (axes i) := by
  let e : E ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) := toDual ℝ E
  let d : (E →L[ℝ] ℝ) →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
  rw [coords_apply, ← EuclideanSpace.inner_basisFun_real]
  change inner ℝ (fderiv ℝ (d ∘ fderiv ℝ φ) q (axes j)) (axes i) = _
  rw [fderiv_comp q d.differentiableAt hd, d.fderiv, ContinuousLinearMap.comp_apply]
  exact toDual_symm_apply (𝕜 := ℝ)

lemma hess_symmetric (hc : ContDiff ℝ ∞ φ) (q : E) :
    (coords (fderiv ℝ (u₀ φ) q))ᵀ = coords (fderiv ℝ (u₀ φ) q) := by
  ext i j
  rw [Matrix.transpose_apply, hess_entry hc, hess_entry hc]
  exact (contDiffAt_infty.mp hc.contDiffAt 2).isSymmSndFDerivAt (by simp) _ _

lemma lap_formula (φ : Potential) (q : E) :
    Laplacian.laplacian φ q = ∑ i, fderiv ℝ (fderiv ℝ φ) q (axes i) (axes i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ axes]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (bilinearIteratedFDerivTwo_eq_iteratedFDeriv (𝕜 := ℝ) φ q _ _).symm

lemma trace_hess (hc : ContDiff ℝ ∞ φ) (q : E) :
    (coords (fderiv ℝ (u₀ φ) q)).trace = Laplacian.laplacian φ q := by
  rw [lap_formula]
  exact Finset.sum_congr rfl fun i _ => hess_entry hc q i i

lemma lap_cont (hc : ContDiff ℝ ∞ φ) : Continuous (Laplacian.laplacian φ) := by
  rw [funext (lap_formula φ)]
  have h := (hc.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun _ _ => (h.clm_apply continuous_const).clm_apply continuous_const

lemma lap_periodic (hp : Periodic3 φ) : Periodic3 (Laplacian.laplacian φ) := by
  intro x y h
  rw [lap_formula, lap_formula, hp.derivative.derivative x y h]

lemma lap_shift (φ : Potential) (a x : E) :
    Laplacian.laplacian (fun y => φ (y + a)) x = Laplacian.laplacian φ (x + a) := by
  rw [lap_formula, lap_formula, show fderiv ℝ (fun y => φ (y + a)) =
    fun y => fderiv ℝ φ (y+a) from funext fun _ => fderiv_comp_add_right a,
    fderiv_comp_add_right]

lemma lap_mean_zero (hp : Periodic3 φ) (hc : ContDiff ℝ ∞ φ) :
    (∫ x, Laplacian.laplacian φ x ∂dq) = 0 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ φ) := hc.fderiv_right (by simp)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv (by simp)
  have hi (i : Fin 3) : Integrable (fun x => fderiv ℝ (fderiv ℝ φ) x (axes i) (axes i)) dq :=
    integrable_dq_cont ((h2.clm_apply continuous_const).clm_apply continuous_const)
  simp_rw [lap_formula]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp' : Periodic3 (fun x => fderiv ℝ φ x (axes i)) :=
    fun x y h => congrArg (fun L : E →L[ℝ] ℝ => L (axes i)) (hp.derivative x y h)
  have he := integral_direction_dq hp' (h1.clm_apply contDiff_const) (axes i)
  have hs (x : E) : fderiv ℝ (fun y => fderiv ℝ φ y (axes i)) x (axes i) =
      fderiv ℝ (fderiv ℝ φ) x (axes i) (axes i) := by
    rw [fderiv_clm_apply (h1.differentiable (by simp) x) (differentiableAt_const _)]
    simp
  simpa only [hs] using he

lemma lap_bound (hp : Periodic3 φ) (hc : ContDiff ℝ ∞ φ) :
    ∃ Θ : ℝ, ∀ q, (coords (fderiv ℝ (u₀ φ) q)).trace ≤ Θ := by
  obtain ⟨C,hC⟩ := (lap_periodic hp).bounded (lap_cont hc)
  refine ⟨C, fun q => ?_⟩
  rw [trace_hess hc]
  exact (le_abs_self _).trans (hC q)

/-- A nonconstant periodic velocity potential has at least one compressing label. -/
theorem compression {Γ : Potential} {K : Field} (hg : IsGreen Γ K) (hφ : Datum φ) :
    ∃ q, (coords (fderiv ℝ (u₀ φ) q)).trace < 0 := by
  obtain ⟨⟨hp,hc,hm⟩, x,y,hxy⟩ := hφ
  by_contra! hn
  have hn' (q : E) : 0 ≤ Laplacian.laplacian φ q := (trace_hess hc q) ▸ hn q
  have hz (a : E) : φ a = 0 := by
    let ψ := fun x => φ (x + a)
    have hψ : ContDiff ℝ ∞ ψ := hc.comp (contDiff_id.add contDiff_const)
    have hs : 0 ≤ Laplacian.laplacian ψ := fun q => (lap_shift φ a q).symm ▸ hn' (q+a)
    have hae := (integral_eq_zero_iff_of_nonneg hs
      (integrable_dq_cont (lap_cont hψ))).mp (lap_mean_zero (hp.shift a) hψ)
    have hG := hg.2.2.2.2.2.1 ψ (hp.shift a) hψ
    have h0 : (∫ q, Γ q * Laplacian.laplacian ψ q ∂dq) = 0 := by
      have h0' : (fun q => Γ q * Laplacian.laplacian ψ q) =ᵐ[dq] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae] with q hq
        exact (congrArg (Γ q * ·) hq).trans (mul_zero _)
      rw [integral_congr_ae h0', integral_zero]
    have hmean : (∫ q, ψ q ∂dq) = 0 := (integral_add_dq hp hc.continuous a).trans hm
    rw [h0, hmean, sub_zero] at hG
    simpa only [ψ, zero_add] using hG.symm
  exact hxy ((hz x).trans (hz y).symm)

end ColdSheet.Three
