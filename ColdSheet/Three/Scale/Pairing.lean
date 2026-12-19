/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Calculus
import ColdSheet.Three.Scale.Secant
import ColdSheet.Three.Before.Raw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

variable {C M l : ℝ} {n k j : ℕ} {q u v : E} {Y : Field}

def cellD (k : ℕ) (Y : Field) (q u : E) := fderiv ℝ (shell k) (Y q-Y u)
def pair (k : ℕ) (Y : Field) (q v : E) (j : ℕ) :=
  ∫ u, cellD k Y q u (sec Y u v j) ∂dq

lemma cell_cont (h : Model Y l M n) (k : ℕ) (q : E) : Continuous (cellD k Y q) :=
  (deriv_cont k).comp (continuous_const.sub h.smooth.continuous)

lemma cell_per (h : Model Y l M n) (k : ℕ) (q : E) : Periodic3 (cellD k Y q) :=
  shift_kernel h.lift (Kernel.periodic_per _).derivative q

lemma pair_zero (h : Model Y l M n) (k : ℕ) (q v : E) :
    (∫ u, cellD k Y q u (fderiv ℝ Y u v) ∂dq) = 0 := by
  let P := fun u => shell k (Y q-Y u)
  have hp : Periodic3 P := shift_kernel h.lift (Kernel.periodic_per _) _
  have hc : ContDiff ℝ ∞ P := (shell_smooth k).comp (contDiff_const.sub h.smooth)
  have he (u : E) : fderiv ℝ P u v = -cellD k Y q u (fderiv ℝ Y u v) := by
    have hd := ((shell_smooth k).differentiable (by simp) _).hasFDerivAt.comp
      (f := fun u => Y q-Y u) u (((h.smooth.differentiable (by simp) u).hasFDerivAt).const_sub (Y q))
    rw [show fderiv ℝ P u = _ from hd.fderiv]
    exact map_neg (cellD k Y q u) (fderiv ℝ Y u v)
  have hz := BeforeTime.vector_mean hp hc v
  simp only [he,integral_neg,neg_eq_zero] at hz
  exact hz

lemma pair_limit (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) (hv : ‖v‖ ≤ 1) :
    Tendsto (pair k Y q v) atTop (𝓝 0) := by
  rw [←pair_zero h k q v]
  apply tendsto_integral_of_dominated_convergence (fun _ => C / scale k ^ 3 * M)
  · intro j
    exact ((cell_cont h k q).clm_apply (sec_cont h v j)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    refine Eventually.of_forall fun u => ?_
    exact ((cellD k Y q u).le_of_opNorm_le (b.first _ _) _).trans
      (mul_le_mul_of_nonneg_left (sec_bound h hv u j) ((norm_nonneg _).trans (b.first k (Y q-Y u))))
  · exact Eventually.of_forall fun u => ((cellD k Y q u).continuous.tendsto _).comp (sec_limit h u v)

lemma swap_pair {P : E → Mat} {g : Field} (hp : Periodic3 P) (hc : Continuous P)
    (hg : Periodic3 g) (hd : Continuous g) (w : E) :
    (∫ u, P u (g (u-w) - g (u+w)) ∂dq) =
      ∫ u, (P (u+w)-P (u+ -w)) (g u) ∂dq := by
  have hs (v : E) : Continuous (fun u => g (u-v)) := hd.comp (continuous_id.sub continuous_const)
  have he (v : E) : (∫ u, P u (g (u-v)) ∂dq) = ∫ u, P (u+v) (g u) ∂dq := by
    have ht : Periodic3 (fun u => P u (g (u-v))) := by
      intro x y hxy
      dsimp only
      rw [hp _ _ hxy,hg (x-v) (y-v) (by rw [proj_sub,proj_sub,hxy])]
    have hh := int_shift ht (hc.clm_apply (hs v)) v
    simpa only [add_sub_cancel_right] using hh.symm
  have h₁ (v : E) : Integrable (fun u => P u (g (u-v))) dq := integrable_dq_cont (hc.clm_apply (hs _))
  have h₂ (v : E) : Integrable (fun u => P (u+v) (g u)) dq :=
    integrable_dq_cont ((hc.comp (continuous_id.add continuous_const)).clm_apply hd)
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  rw [integral_sub (h₂ w) (h₂ (-w))]
  rw [←he,←he,←integral_sub (h₁ w) (h₁ (-w))]
  simp only [sub_neg_eq_add]

lemma pair_delta (h : Model Y l M n) (k j : ℕ) (q v : E) :
    let w := scale (j+1) • v
    pair k Y q v (j+1) - pair k Y q v j =
      ((2:ℝ)⁻¹ * (scale j)⁻¹) •
        ∫ u, (cellD k Y q (u+w)-cellD k Y q (u+ -w)) (secondDiff Y u w) ∂dq := by
  intro w
  have hp : Periodic3 (fun u => secondDiff Y u w) := by
    have he : secondDiff (Y-id) = secondDiff Y := by
      funext u z
      simp only [secondDiff,Pi.sub_apply,id,two_smul]
      abel
    rw [←he]
    exact periodic_second (fun x y hxy => h.lift x y hxy) _
  have hd : Continuous (fun u => secondDiff Y u w) :=
    ((h.smooth.continuous.comp (continuous_id.add continuous_const)).add
      (h.smooth.continuous.comp (continuous_id.sub continuous_const))).sub
      (h.smooth.continuous.const_smul (2:ℝ))
  have hi (i : ℕ) : Integrable (fun u => cellD k Y q u (sec Y u v i)) dq :=
    integrable_dq_cont ((cell_cont h k q).clm_apply (sec_cont h _ _))
  rw [pair,pair,←integral_sub (hi (j+1)) (hi j),
    ← swap_pair (cell_per h k q) (cell_cont h k q) hp hd w,←integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [←map_sub,sec_delta,map_smul]

end ColdSheet.Three.Scale
