/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Shell
import ColdSheet.Three.Scale.Sparse

/-! Local Taylor estimates for a single annular field. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry
open Metric

structure Bounds (C : ℝ) : Prop where
  one : 1 ≤ C
  charge : ∀ k x, ‖Scale.charge k x‖ ≤ C / scale k ^ 3
  first : ∀ k x, ‖fderiv ℝ (shell k) x‖ ≤ C / scale k ^ 3
  second : ∀ k x, ‖fderiv ℝ (fderiv ℝ (shell k)) x‖ ≤ C / scale k ^ 4

lemma bounds : ∃ C, Bounds C := by
  obtain ⟨C,hC,h⟩ := shape_bounds
  refine ⟨C,hC,fun k x => rescale_norm (fun y => (h y).1) 3 k x,?_,?_⟩
  · intro k x
    rw [shell_D]
    exact rescale_norm (fun y => (h y).2.1) 3 k x
  · intro k x
    rw [shell_DD]
    exact rescale_norm (fun y => (h y).2.2) 4 k x

variable {C M l : ℝ} {n k j : ℕ} {x y q u : E} {Y : Field}

lemma Bounds.pos (h : Bounds C) : 0 < C := zero_lt_one.trans_le h.one

def D (k : ℕ) (Y : Field) (q : E) : Mat := ∫ u, fderiv ℝ (shell k) (Y q-Y u) ∂dq
def B (k : ℕ) (Y : Field) (q : E) : ℝ := ∫ u, charge k (Y q-Y u) ∂dq

lemma shell_vanish (hu : ¬ hit Y k q u) :
    shell k (Y q-Y u) = 0 ∧ fderiv ℝ (shell k) (Y q-Y u) = 0 := by
  have hh : scale k < td (Y q-Y u) 0 := by rw [td_sub]; exact lt_of_not_ge hu
  rw [shell_D]
  exact ⟨rescale_vanish shape_out 2 k _ hh,rescale_vanish (deriv_out shape_out) 3 k _ hh⟩

lemma B_bound (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) :
    ‖B k Y q‖ ≤ 8*C/l := by
  have hp := scale_pos k
  have hc := b.pos
  refine ((h.sparse k q).bound (f := fun u => charge k (Y q-Y u))
    (show 0 ≤ C / scale k ^ 3 by positivity) (fun u hu => ⟨?_,b.charge _ _⟩)).trans ?_
  · by_contra hhit
    apply hu
    exact rescale_vanish (fun _ => Kernel.R_outside) 3 _ _ (by rw [td_sub]; exact lt_of_not_ge hhit)
  · have hl := h.pos
    field_simp
    exact le_rfl

lemma D_bound (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) :
    ‖D k Y q‖ ≤ 8*C/l := by
  have hp := scale_pos k
  have hc := b.pos
  refine ((h.sparse k q).bound (f := fun u => fderiv ℝ (shell k) (Y q-Y u))
    (show 0 ≤ C / scale k ^ 3 by positivity) (fun u hu =>
      ⟨by by_contra hh; exact hu (shell_vanish hh).2,b.first _ _⟩)).trans ?_
  have hl := h.pos
  field_simp
  exact le_rfl

lemma shell_lip (b : Bounds C) (k : ℕ) (x y : E) :
    ‖shell k x-shell k y‖ ≤ C / scale k ^ 3 * ‖x-y‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (shell_smooth k).differentiable (by simp) z)
    (fun z _ => b.first k z) (mem_univ y) (mem_univ x)

lemma shell_der_lip (b : Bounds C) (k : ℕ) (x y : E) :
    ‖fderiv ℝ (shell k) x-fderiv ℝ (shell k) y‖ ≤ C / scale k ^ 4 * ‖x-y‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((shell_smooth k).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
    (fun z _ => b.second k z) (mem_univ y) (mem_univ x)

def osc (C M : ℝ) (k j : ℕ) := 2*M*C / scale k ^ 3 * min 1 (scale j / scale k)

lemma osc_nonneg (b : Bounds C) (hm : 1 ≤ M) (k j : ℕ) : 0 ≤ osc C M k j := by
  have hp := scale_pos k
  have hs := scale_pos j
  have hc := b.pos
  have hm' := zero_lt_one.trans_le hm
  unfold osc
  positivity

lemma derivative_osc (b : Bounds C) (hm : 1 ≤ M)
    (k : ℕ) (hxy : ‖x-y‖ ≤ 2*M*scale j) :
    ‖fderiv ℝ (shell k) x - fderiv ℝ (shell k) y‖ ≤ osc C M k j := by
  have hr := scale_pos k
  have hc := b.pos
  have hm' := zero_lt_one.trans_le hm
  rw [osc,mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min ((norm_sub_le _ _).trans ((add_le_add (b.first k x)
    (b.first k y)).trans ?_)) ((shell_der_lip b k x y).trans ?_)
  · rw [←add_div]
    exact div_le_div_of_nonneg_right (by nlinarith only [hm,hc]) (by positivity)
  · refine (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ C / scale k ^ 4)).trans_eq ?_
    field_simp

lemma taylor (b : Bounds C) (hm : 1 ≤ M) (k : ℕ) (hxy : ‖x-y‖ ≤ 2*M*scale j) :
    ‖shell k x - shell k y - fderiv ℝ (shell k) y (x-y)‖ ≤ osc C M k j * ‖x-y‖ := by
  apply (convex_closedBall y (2*M*scale j)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (shell_smooth k).differentiable (by simp) z)
    (fun z hz => derivative_osc b hm k (by rw [←dist_eq_norm]; exact mem_closedBall.mp hz))
    (mem_closedBall_self ((norm_nonneg _).trans hxy))
    (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hxy))

lemma deriv_cont (k : ℕ) : Continuous (fderiv ℝ (shell k)) :=
  (shell_smooth k).continuous_fderiv (by simp)

lemma D_int (h : Model Y l M n) (k : ℕ) (q : E) :
    Integrable (fun u => fderiv ℝ (shell k) (Y q-Y u)) dq :=
  integrable_dq_cont ((deriv_cont k).comp (continuous_const.sub h.smooth.continuous))

lemma D_apply (h : Model Y l M n) (k : ℕ) (q w : E) :
    D k Y q w = ∫ u, fderiv ℝ (shell k) (Y q-Y u) w ∂dq :=
  ContinuousLinearMap.integral_apply (D_int h k q) _

lemma int_shift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : E → V} (hp : Periodic3 f) (hc : Continuous f) (v : E) :
    (∫ u, f (u+v) ∂dq) = ∫ u, f u ∂dq := by
  have hp' : Periodic3 (fun x => f (v-x)) := fun x y h => hp _ _ (by rw [proj_sub,proj_sub,h])
  have hc' : Continuous (fun x => f (v-x)) := hc.comp (continuous_const.sub continuous_id)
  have he := integral_sub_dq hp' hc'.measurable 0
  rw [integral_sub_dq hp hc.measurable v] at he
  simpa only [zero_sub,sub_neg_eq_add,add_comm v] using he

lemma shift_kernel {V : Type} {g : E → V} (hy : Lift Y) (hg : Periodic3 g) (q : E) :
    Periodic3 (fun u => g (Y q-Y u)) := by
  intro x y hxy
  exact hg _ _ (by rw [proj_sub,proj_sub,lift_td_eq hy hxy])

end ColdSheet.Three.Scale
