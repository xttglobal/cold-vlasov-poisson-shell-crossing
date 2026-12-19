/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Model

/-! Volume of preimages of balls, with arbitrary common shifts in the labels. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry
open Classical

variable {Y : Field} {l M : ℝ} {n : ℕ} {u q : E}

lemma td_sub (x y : E) : td (x-y) 0 = td x y := by
  rw [← norm_wrap,sub_zero,norm_wrap]

lemma td_add (x y z : E) : td (x+z) (y+z) = td x y := by
  rw [←td_sub,add_sub_add_right_eq_sub,td_sub]

structure Sparse (a : ℝ) (P : E → Prop) : Prop where
  meas : MeasurableSet {u | P u}
  vol : dq.real {u | P u} ≤ a

variable {a b A : ℝ} {P Q : E → Prop}

lemma Sparse.or (hp : Sparse a P) (hq : Sparse b Q) :
    Sparse (a+b) (fun u => P u ∨ Q u) :=
  ⟨hp.meas.union hq.meas,(measureReal_union_le _ _).trans (add_le_add hp.vol hq.vol)⟩

lemma Sparse.add (hp : Sparse a P) (h : Periodic3 P) (v : E) :
    Sparse a (fun u => P (u+v)) := by
  have hm : MeasurableSet {u | P (u+v)} := hp.meas.preimage (measurable_id.add measurable_const)
  let g := {u | P u}.indicator (fun _ => (1:ℝ))
  have hg : Periodic3 g := by
    intro x y hxy
    by_cases hh : P y <;> simp [g,h x y hxy,hh]
  have he := integral_add_dq_measurable hg (measurable_const.indicator hp.meas) v
  have he' : (fun u => g (u+v)) = {u | P (u+v)}.indicator (fun _ => (1:ℝ)) := by
    funext u
    by_cases hh : P (u+v) <;> simp [g,hh]
  rw [he',integral_indicator_const 1 hm,integral_indicator_const 1 hp.meas,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact ⟨hm,he.le.trans hp.vol⟩

lemma Sparse.reflect (hp : Sparse a P) (h : Periodic3 P) (v : E) :
    Sparse a (fun u => P (v-u)) := by
  have hm : MeasurableSet {u | P (v-u)} := hp.meas.preimage (measurable_const.sub measurable_id)
  let g := {u | P u}.indicator (fun _ => (1:ℝ))
  have hg : Periodic3 g := by
    intro x y hxy
    by_cases hh : P y <;> simp [g,h x y hxy,hh]
  have he := integral_sub_dq hg (measurable_const.indicator hp.meas) v
  have he' : (fun u => g (v-u)) = {u | P (v-u)}.indicator (fun _ => (1:ℝ)) := by
    funext u
    by_cases hh : P (v-u) <;> simp [g,hh]
  rw [he',integral_indicator_const 1 hm,integral_indicator_const 1 hp.meas,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact ⟨hm,he.le.trans hp.vol⟩

lemma Sparse.bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hp : Sparse a P) {f : E → V} (hA : 0 ≤ A)
    (h : ∀ u, f u ≠ 0 → P u ∧ ‖f u‖ ≤ A) : ‖∫ u, f u ∂dq‖ ≤ a * A := by
  let g := {u | P u}.indicator (fun _ => A)
  have hg : Integrable g dq := (integrable_const _).indicator hp.meas
  have hle (u : E) : ‖f u‖ ≤ g u := by
    by_cases hf : f u = 0
    · rw [hf,norm_zero]
      exact indicator_nonneg (fun _ _ => hA) _
    rw [show g u = A from indicator_of_mem (h u hf).1 _]
    exact (h u hf).2
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hle)).trans ?_
  rw [integral_indicator_const _ hp.meas,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hp.vol hA

def hit (Y : Field) (k : ℕ) (q u : E) : Prop := td (Y q) (Y u) ≤ scale k

lemma Model.hit_per (h : Model Y l M n) (k : ℕ) (q : E) : Periodic3 (hit Y k q) := by
  intro x y hxy
  simp only [hit,td,lift_td_eq h.lift hxy]

lemma Model.sparse (h : Model Y l M n) (k : ℕ) (q : E) :
    Sparse (8*scale k^3 / l) (hit Y k q) := by
  let S := {x | td (Y q) x ≤ scale k}
  have hm : MeasurableSet S := isClosed_le
    (continuous_td.comp (continuous_const.prodMk continuous_id)) continuous_const |>.measurableSet
  have ht : dq.real S ≤ (2*scale k)^3 := by
    refine (measureReal_mono ?_).trans (box_bound (Y q) (scale_pos k))
    intro x hx i _
    exact Metric.mem_closedBall.mpr ((circle_le_td _ _ _).trans
      ((td_comm _ _).le.trans hx))
  have hu : MeasurableSet {u | hit Y k q u} := hm.preimage h.smooth.continuous.measurable
  let g := S.indicator (fun _ => (1:ℝ))
  have hg : Periodic3 g := by
    intro x y hx
    simp only [g,indicator,S,mem_setOf,td,hx]
  have hj (x) : 0 < ColdSheet.Three.jac Y x := h.pos.trans_le (h.floor x)
  have he := integral_rho h.lift (h.smooth.differentiable (by simp)) h.bij hj hg
  have he' : (fun u => g (Y u)) = {u | hit Y k q u}.indicator (fun _ => (1:ℝ)) := by
    funext u
    simp only [g,S,hit,indicator,mem_setOf]
  rw [he',integral_indicator_const 1 hu,smul_eq_mul,mul_one] at he
  have hi : Integrable g dq := (integrable_const _).indicator hm
  have hi' : Integrable (fun x => rho Y x • g x) dq := by
    have heq : (fun x => rho Y x • g x) = S.indicator (rho Y) := by
      funext x
      by_cases hx : x ∈ S <;> simp [g,hx]
    rw [heq]
    exact (integrable_dq_cont (rho_smooth h.smooth hj h.bij).continuous).indicator hm
  refine ⟨hu,he.le.trans ((integral_mono hi' (hi.const_mul l⁻¹) ?_).trans ?_)⟩
  · intro x
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h.pos (h.floor _))
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  · rw [integral_const_mul,integral_indicator_const 1 hm,smul_eq_mul,mul_one]
    exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr h.pos.le)).trans_eq (by ring)

end ColdSheet.Three.Scale
