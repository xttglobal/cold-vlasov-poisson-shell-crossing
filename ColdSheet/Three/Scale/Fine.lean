/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Calculus

/-! Reflection on label space cancels the odd part on shells smaller than
the smallest observation scale after applying the inverse Lipschitz bound. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

variable {C M l : ℝ} {n k j : ℕ} {q u : E} {Y : Field}

lemma reflect_distance (q u : E) : td q (q+q-u) = td q u := by
  rw [td_comm,←td_sub,show q+q-u-q = q-u by abel,td_sub]

lemma reflect_even (h : Model Y l M n) (hu : td q u ≤ scale k) :
    ‖(Y q-Y u) - -(Y q-Y (q+q-u))‖ ≤ scale k * modulus Y (scale k) := by
  obtain ⟨x,hx,hx'⟩ := nearest u q
  have hx₀ : ‖x-q‖ ≤ scale k := hx'.trans_le ((td_comm u q).le.trans hu)
  have he : (Y q-Y u) - -(Y q-Y (q+q-u)) = -secondDiff Y q (x-q) := by
    have h₁ := h.lift x u hx
    have h₂ := h.lift (q+q-x) (q+q-u) (by rw [proj_sub,proj_sub,hx])
    dsimp only at h₁ h₂
    rw [secondDiff,two_smul,show q+(x-q) = x by abel,show q-(x-q) = q+q-x by abel,
      sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂]
    generalize Y (q+q-u) = a, Y u = b, Y q = c
    abel
  rw [he,norm_neg]
  exact lift_diff_le_modulus h.lift h.smooth.continuous (scale_pos _) _ _ hx₀

lemma reflect_shell (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) :
    ‖F (shell k) Y q‖ ≤ 16*C/l * (scale (k-n) * modulus Y (scale (k-n))) := by
  let g := fun u => shell k (Y q-Y u)
  have hp : Periodic3 g := shift_kernel h.lift (Kernel.periodic_per _) q
  have hc : Continuous g := (shell_smooth k).continuous.comp (continuous_const.sub h.smooth.continuous)
  have hi := integrable_dq_cont hc
  have he : (∫ u, g u + g (q+q-u) ∂dq) = F (shell k) Y q + F (shell k) Y q := by
    rw [integral_add hi (integrable_sub_dq hp hi _),integral_sub_dq hp hc.measurable]
    rfl
  have hs := (h.sparse k q).or ((h.sparse k q).reflect (h.hit_per k q) (q+q))
  have hr := scale_pos k
  have hR := scale_pos (k-n)
  have hm := modulus_nonneg Y hR.le
  have hC := b.pos
  have hl := h.pos
  have hhalf : ‖F (shell k) Y q‖ ≤ ‖F (shell k) Y q + F (shell k) Y q‖ := by
    rw [←two_smul ℝ,norm_smul,Real.norm_of_nonneg zero_le_two]
    exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
  rw [←he] at hhalf
  refine hhalf.trans ((hs.bound (f := fun u => g u + g (q+q-u))
    (by positivity : 0 ≤ C / scale k ^ 3 * (scale (k-n) * modulus Y (scale (k-n)))) ?_).trans ?_)
  · intro u hu
    have hh : hit Y k q u ∨ hit Y k q (q+q-u) := by
      by_contra! hh
      exact hu (by unfold g; rw [(shell_vanish hh.1).1,(shell_vanish hh.2).1,zero_add])
    have hq : td q u ≤ scale (k-n) := by
      rcases hh with hu'|hu'
      · exact h.close hu'
      · rw [←reflect_distance]; exact h.close hu'
    refine ⟨hh,?_⟩
    unfold g
    rw [←sub_neg_eq_add,←shell_odd]
    exact (shell_lip b _ _ _).trans (mul_le_mul_of_nonneg_left (reflect_even h hq) (by positivity))
  · apply le_of_eq
    field_simp
    <;> ring

theorem fine (h : Model Y l M n) (b : Bounds C) (hk : j ≤ k-n) (q v : E) :
    ‖secondDiff (F (shell k) Y) q v‖ ≤ 64*C/l * (scale j * env Y j) * blur (k-n) j := by
  have hl := h.pos
  have hs := scale_pos j
  have hc := b.pos
  refine (diff_le_of_bounded (reflect_shell h b k) q v).trans ?_
  have he := mul_le_mul_of_nonneg_left (env_small h.lift h.smooth hk)
    (by positivity : 0 ≤ 64*C/l*scale j)
  calc
    _ = 64*C/l*scale j * (scale (k-n) / scale j * modulus Y (scale (k-n))) := by
      field_simp
      <;> ring
    _ ≤ _ := he.trans_eq (by ring)

end ColdSheet.Three.Scale
