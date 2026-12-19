/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Pairing

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

variable {C M l : ℝ} {n k j : ℕ} {q u v : E} {Y : Field}

lemma cell_diff (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q u w : E) :
    ‖cellD k Y q (u+w) - cellD k Y q (u+ -w)‖ ≤ C / scale k ^ 4 * (M * (2*‖w‖)) := by
  have hm := zero_lt_one.trans_le h.one
  have hc := b.pos
  have hs := scale_pos k
  refine (shell_der_lip b k _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sub_sub_sub_cancel_left]
  refine (h.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
  rw [add_sub_add_left_eq_sub,norm_sub_rev,sub_neg_eq_add,←two_smul ℝ,norm_smul,
    Real.norm_of_nonneg zero_le_two]

lemma pair_inc (h : Model Y l M n) (b : Bounds C) (hk : k ≤ j) (q : E) (hv : ‖v‖ ≤ 1) :
    ‖pair k Y q v (j+1) - pair k Y q v j‖ ≤
      8*M*C/l * env Y k * blur (j+1) k := by
  let w := scale (j+1) • v
  let g := fun u => (cellD k Y q (u+w)-cellD k Y q (u+ -w)) (secondDiff Y u w)
  have hw : ‖w‖ ≤ scale (j+1) := step_size hv _
  have hh := (h.sparse k q).add (h.hit_per k q)
  have hp := (hh w).or (hh (-w))
  have hm := zero_lt_one.trans_le h.one
  have hc := b.pos
  have hl := h.pos
  have hs := scale_pos k
  have ht := scale_pos (j+1)
  have hj := scale_pos j
  have ha := modulus_nonneg Y ht.le
  have hi : ‖∫ u, g u ∂dq‖ ≤ (8*scale k^3 / l + 8*scale k^3/l) *
      ((C / scale k ^ 4 * (M * (2*scale (j+1)))) * (scale (j+1) * modulus Y (scale (j+1)))) := by
    refine hp.bound (by positivity) ?_
    intro u hu
    refine ⟨?_,?_⟩
    · by_contra! hbad
      apply hu
      simp only [g,cellD,(shell_vanish hbad.1).2,(shell_vanish hbad.2).2,sub_self,zero_apply]
    · refine ((cellD k Y q (u+w)-cellD k Y q (u+ -w)).le_opNorm _).trans
        (mul_le_mul ((cell_diff h b k q u w).trans ?_)
          (lift_diff_le_modulus h.lift h.smooth.continuous ht u w hw) (norm_nonneg _) (by positivity))
      gcongr
  have hb := mul_le_mul_of_nonneg_left (env_small h.lift h.smooth (show k ≤ j+1 from hk.trans (Nat.le_succ _)))
    (show 0 ≤ 8*M*C/l by positivity)
  rw [pair_delta h,norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2⁻¹ * (scale j)⁻¹)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2:ℝ)⁻¹ * (scale j)⁻¹)).trans ?_
  refine le_trans (le_of_eq ?_) (hb.trans_eq (by ring))
  rw [scale_succ]
  field_simp
  <;> ring

lemma pair_bound (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) (hv : ‖v‖ ≤ 1) :
    ‖pair k Y q v k‖ ≤ 64*M*C/l * env Y k := by
  have hm := zero_lt_one.trans_le h.one
  have hc := b.pos
  have hl := h.pos
  have he := env_nonneg Y k
  have hp : 0 ≤ 8*M*C/l * env Y k := by positivity
  let f := pair k Y q v
  have hi (i : ℕ) (hki : k ≤ i) :
      ‖f i-f k‖ ≤ 8*M*C/l * env Y k * ∑ r ∈ Finset.range (i+1), blur r k := by
    induction i, hki using Nat.le_induction with
    | base =>
      rw [sub_self,norm_zero]
      exact mul_nonneg hp (Finset.sum_nonneg fun i _ => blur_nonneg _ _)
    | succ i hi ih =>
      rw [Finset.sum_range_succ,mul_add]
      refine (norm_sub_le_norm_sub_add_norm_sub (f (i+1)) (f i) (f k)).trans ?_
      exact (add_le_add (pair_inc h b hi q hv) ih).trans_eq (add_comm _ _)
  have ht : Tendsto (fun i => ‖f i-f k‖) atTop (𝓝 ‖0-f k‖) :=
    ((pair_limit h b k q hv).sub_const (f k)).norm
  rw [zero_sub,norm_neg] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop k] with i hi'
  exact (hi i hi').trans ((mul_le_mul_of_nonneg_left (blur_sum _ _) hp).trans_eq (by ring))

lemma sec_project (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) (hv : ‖v‖ ≤ 1) :
    ‖D k Y q (sec Y q v k)‖ ≤ 144*M*C/l * loss n * env Y k := by
  have hm := zero_lt_one.trans_le h.one
  have hc := b.pos
  have hl := h.pos
  have he := env_nonneg Y k
  have hs := scale_pos k
  have hn := loss_pos n
  have hh : ‖D k Y q (sec Y q v k)-pair k Y q v k‖ ≤ 80*C/l * loss n * env Y k := by
    have hi : Integrable (fun u => cellD k Y q u (sec Y q v k)) dq :=
      integrable_dq_cont ((cell_cont h k q).clm_apply continuous_const)
    have hj : Integrable (fun u => cellD k Y q u (sec Y u v k)) dq :=
      integrable_dq_cont ((cell_cont h k q).clm_apply (sec_cont h _ _))
    rw [D_apply h,pair]
    change ‖(∫ u, cellD k Y q u (sec Y q v k) ∂dq) - _‖ ≤ _
    rw [← integral_sub hi hj]
    refine ((h.sparse k q).bound
      (show 0 ≤ C/scale k^3 * (10 * (loss n * env Y k)) by positivity) ?_).trans_eq ?_
    · intro u hu
      have hh : hit Y k q u := by
        by_contra hh
        exact hu (by simp [cellD,(shell_vanish hh).2])
      rw [←map_sub]
      exact ⟨hh,((cellD k Y q u).le_of_opNorm_le (b.first _ _) _).trans
        (mul_le_mul_of_nonneg_left (sec_mixed h hv hh) (by positivity))⟩
    · field_simp
      <;> ring
  refine (norm_le_norm_sub_add _ (pair k Y q v k)).trans ((add_le_add hh (pair_bound h b k q hv)).trans ?_)
  have h₁ := le_mul_of_one_le_left (by positivity : 0 ≤ 80*C/l * loss n * env Y k) h.one
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ 64*M*C/l * env Y k) (one_loss n)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem project (h : Model Y l M n) (b : Bounds C) (k : ℕ) (q : E) :
    ‖(D k Y q).comp (slope Y q k)‖ ≤ 3*(144*M*C/l * loss n * env Y k) := by
  have hm := zero_lt_one.trans_le h.one
  have hc := b.pos
  have hl := h.pos
  have he := env_nonneg Y k
  have hn := loss_pos n
  apply Kernel.norm_le_from_frame _ (by positivity)
  intro i
  rw [show Kernel.frame = axes from rfl,ContinuousLinearMap.comp_apply,slope_axis]
  exact sec_project h b k q (axes.norm_eq_one i).le

end ColdSheet.Three.Scale
