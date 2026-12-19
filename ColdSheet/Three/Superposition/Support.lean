/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Continuity

/-! Coercivity localises every negative-action minimising path. -/
noncomputable section
open MeasureTheory Set Filter Function intervalIntegral
namespace ColdSheet.Three.Weak.SP

variable {L : Cost} {a M R T : ℝ}

lemma short_arc_far {t r : ℝ} (u : Control) (hr : r ∈ Icc 0 t) {x : Ambient}
    (hx : R + T*M/a < ‖x‖) (hh : (∫ s in (0:ℝ)..t, ‖u.val s‖) < T*M/a) :
    R < ‖arc u (t,x) r‖ := by
  have hi : ‖∫ s in r..t, u.val s‖ ≤ T*M/a := by
    refine (intervalIntegral.norm_integral_le_integral_norm hr.2).trans ?_
    exact (intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Eventually.of_forall fun _ => norm_nonneg _) (u.property 0 t).norm).trans hh.le
  exact (lt_sub_iff_add_lt.mpr ((add_le_add le_rfl hi).trans_lt hx)).trans_le
    (norm_sub_norm_le x (∫ s in r..t, u.val s))

lemma nonnegative_far (hL : Nice L) (hb : Bounds L a M R) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : Ambient} (hx : R + T*M/a < ‖x‖) (u : Control) :
    0 ≤ ∫ r in (0:ℝ)..t, bill L u (t,x) r := by
  by_cases h : T*M ≤ a * (∫ r in (0:ℝ)..t, ‖u.val r‖)
  · refine le_trans ?_ (bill_lower hL hb u (t,x) ht.1)
    rw [sub_zero]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ht.2 hb.2.1).trans h)
  have hh : (∫ r in (0:ℝ)..t, ‖u.val r‖) < T*M/a := by
    rw [lt_div_iff₀ ha,mul_comm]
    exact not_le.mp h
  apply intervalIntegral.integral_nonneg ht.1
  intro r hr
  rw [bill,hb.2.2.2.2 (r,arc u (t,x) r) (short_arc_far u hr hx hh)]
  exact mul_nonneg ha.le (norm_nonneg _)

lemma zero_if_far (hL : Nice L) (hb : Bounds L a M R) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : Ambient} (hx : R + T*M/a < ‖x‖) :
    value L (t,x) = 0 := by
  have ht0 := ht.1.trans ht.2
  have hM := hb.2.1
  apply le_antisymm
  · apply (value_le (z := (t,x)) hL ht.1 still).trans
    have hr := (le_add_of_nonneg_right (div_nonneg (mul_nonneg ht0 hM) ha.le)).trans_lt hx
    have he : ∀ r : ℝ, bill L still (t,x) r = 0 := by
      intro r
      simp only [bill,arc,still,intervalIntegral.integral_zero,sub_zero]
      rw [hb.2.2.2.2 (r,x) hr,norm_zero,mul_zero]
    simp only [spent,he,intervalIntegral.integral_zero,le_refl]
  exact le_ciInf (nonnegative_far hL hb ha ht hx)

theorem V_support (hL : Nice L) (hb : Bounds L a M R) (ha : 0 < a) (hT : 0 < T) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : Z, D < ‖z.2‖ → V L T z = 0 := by
  refine ⟨max 1 (R + T*M/a),lt_of_lt_of_le one_pos (le_max_left _ _),fun z hz => ?_⟩
  exact zero_if_far hL hb ha (clamp_mem hT.le z.1) (max_lt_iff.mp hz).2

def penalize (L : Cost) (e : ℝ) : Cost := fun z v => L z v + e*‖v‖

lemma penalize_nice (hL : Nice L) {e : ℝ} (he : 0 ≤ e) : Nice (penalize L e) := by
  have h0 := Nice.error (fun _ => 0) continuous_const (HasCompactSupport.zero)
  change Nice (fun z v => L z v + e*‖v‖)
  simpa only [Pi.add_def,Pi.smul_def,smul_eq_mul,sub_zero] using
    Nice.add hL (Nice.smul e he h0)

lemma penalize_bounds (hb : Bounds L a M R) {e : ℝ} (he : 0 ≤ e) :
    Bounds (penalize L e) (a+e) M R := by
  refine ⟨add_nonneg hb.1 he,hb.2.1,hb.2.2.1,fun z v => ?_,fun z hz v => ?_⟩
  · rw [penalize,add_mul]
    constructor <;> linarith only [(hb.2.2.2.1 z v).1,(hb.2.2.2.1 z v).2]
  · rw [penalize,add_mul,hb.2.2.2.2 z hz]

end ColdSheet.Three.Weak.SP
