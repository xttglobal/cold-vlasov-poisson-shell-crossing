/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Remove a rescaled copy of the singularity. After the substitution
x = s y, the sole surviving term in dimension three has scaling degree
three and pairs its total mass with the value of the test function at zero. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : E → V}

def cut (k : ℕ) (s : ℝ) (f : E → V) : E → V :=
  f - (s⁻¹)^k • (fun x : E => f (s⁻¹ • x))

def pairing (L : V →L[ℝ] V →L[ℝ] ℝ) (f g : E → V) (s : ℝ) :=
  ∫ x, L (f x) (g (s • x))

theorem test_integrable {μ : Measure E} (L : V →L[ℝ] V →L[ℝ] ℝ) (hf : Integrable f μ)
    (hp : Periodic3 g) (hg : Continuous g) : Integrable (fun x => L (f x) (g x)) μ := by
  obtain ⟨C,hC⟩ := hp.bounded hg
  refine Integrable.mono' ((hf.norm.const_mul ‖L‖).mul_const C)
    (L.aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => (L.le_opNorm₂ _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (hC x) (by positivity)

theorem pairing_tendsto (L : V →L[ℝ] V →L[ℝ] ℝ) (hf : Integrable f)
    (hp : Periodic3 g) (hg : Continuous g) :
    Tendsto (pairing L f g) (𝓝[>] 0) (𝓝 (∫ x, L (f x) (g 0))) := by
  obtain ⟨C,hC⟩ := hp.bounded hg
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s x => L (f x) (g (s • x))) (fun x => ‖L‖ * ‖f x‖ * C) ?_ ?_
    ((hf.norm.const_mul ‖L‖).mul_const C) ?_
  · exact Eventually.of_forall fun s => L.aestronglyMeasurable_comp₂
      hf.aestronglyMeasurable (hg.comp (show Continuous (fun x : E => s • x) by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x =>
      (L.le_opNorm₂ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  · refine Eventually.of_forall fun x => ?_
    have hc : Continuous (fun s : ℝ => L (f x) (g (s • x))) :=
      (L (f x)).continuous.comp (hg.comp (continuous_id.smul continuous_const))
    simpa only [zero_smul] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto

theorem integral_cut (L : V →L[ℝ] V →L[ℝ] ℝ) (hf : Integrable f)
    (hp : Periodic3 g) (hg : Continuous g) {k : ℕ} (hk : k ≤ 3) {s : ℝ} (hs : 0 < s) :
    (∫ x, L (cut k s f x) (g x)) =
      (∫ x, L (f x) (g x)) - s^(3-k) * pairing L f g s := by
  have hscaled := test_integrable L ((hf.comp_smul (inv_ne_zero hs.ne')).smul ((s⁻¹)^k))
    hp hg
  simp only [cut, Pi.sub_apply, Pi.smul_apply, map_sub, sub_apply]
  simp only [Pi.smul_apply] at hscaled
  rw [integral_sub (test_integrable L hf hp hg) hscaled]
  congr 1
  have hd := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
    (fun x => L (f x) (g (s • x))) hs.le
  simp only [smul_inv_smul₀ hs.ne', finrank_euclideanSpace_fin, smul_eq_mul] at hd
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [integral_const_mul, hd, pow_sub₀ s hs.ne' hk, inv_pow, pairing]
  ring

theorem cut_tendsto (L : V →L[ℝ] V →L[ℝ] ℝ) (hf : Integrable f)
    (hp : Periodic3 g) (hg : Continuous g) {k : ℕ} (hk : k ≤ 3) :
    Tendsto (fun s => ∫ x, L (cut k s f x) (g x)) (𝓝[>] 0)
      (𝓝 ((∫ x, L (f x) (g x)) - (0:ℝ)^(3-k) * ∫ x, L (f x) (g 0))) := by
  have ht : Tendsto (fun s : ℝ => s^(3-k)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(3-k))) :=
    (continuousWithinAt_id (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto.pow _
  refine (tendsto_const_nhds.sub (ht.mul (pairing_tendsto L hf hp hg))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (integral_cut L hf hp hg hk hs).symm

end ColdSheet.Three.Kernel
