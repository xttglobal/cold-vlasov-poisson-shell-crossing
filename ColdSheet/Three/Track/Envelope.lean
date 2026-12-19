/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A barrier for the error up to the chosen contrast.
Its logarithmic derivative is proportional to the inverse square root
of the gap. The singular factor is then integrable, uniformly in the wave. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ColdSheet.Three.Density.Track

def envelope (L b d s : ℝ) := exp (-(1/2)*L - 2*b*√(d-s))
def speed (L b d s : ℝ) := (b/√(d-s))*envelope L b d s

variable {d s L b C U ζ : ℝ}

lemma envelope_deriv (h : 0 < d-s) (L b : ℝ) :
    HasDerivAt (envelope L b d) (speed L b d s) s := by
  have hd := (((hasDerivAt_id' s).const_sub d).sqrt h.ne').const_mul (2*b)
  have hp := sqrt_pos_of_pos h
  refine ((hd.const_sub (-(1/2)*L)).exp).congr_deriv ?_
  unfold speed envelope
  field_simp
  <;> ring

lemma speed_deriv (h : 0 < d-s) (hb : 0 ≤ b) (L : ℝ) :
    ∃ w, HasDerivAt (speed L b d) w s ∧ b^2 * envelope L b d s / (d-s) ≤ w := by
  have hd := ((hasDerivAt_id' s).const_sub d).sqrt h.ne'
  have hp := sqrt_pos_of_pos h
  have hh := (hasDerivAt_const s b).div hd hp.ne'
  refine ⟨_,hh.mul (envelope_deriv h L b),?_⟩
  have hn : 0 ≤ (0 * √(d-s) - b * (-1 / (2*√(d-s)))) / √(d-s)^2 := by
    rw [zero_mul,zero_sub]
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))) (sq_nonneg _)
  refine le_add_of_nonneg_of_le (mul_nonneg hn (exp_pos _).le) ?_
  rw [Pi.div_apply,speed,← mul_assoc,← sq,div_pow,sq_sqrt h.le,div_mul_eq_mul_div]

lemma small_exp (hζ : 0 < ζ) :
    ∀ᶠ l : ℕ in atTop, (log l)^2 * exp (-(1/2)*log l) ≤ ζ := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (1/2) (by norm_num)
  have hl : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(he.comp hl).eventually (ge_mem_nhds hζ)] with l h
  simpa only [Function.comp_apply,Real.rpow_two] using h

theorem make_envelope (hU : 0 < U) (hC : 0 < C) (hζ : 0 < ζ) :
    ∀ᶠ l : ℕ in atTop, ∀ a ∈ Ioc 0 U, ∃ u v : ℝ → ℝ,
      ContinuousOn u (Icc 0 a) ∧ ContinuousOn v (Icc 0 a) ∧
      ∀ s ∈ Icc 0 a, 1/(l:ℝ) ≤ u s ∧ u s ≤ ζ*(1/(log l)^2) ∧ 0 ≤ v s ∧ v s ≤ 1 ∧
        HasDerivAt u (v s) s ∧ ∃ w, HasDerivAt v w s ∧
          C*log l*u s / (1/(log l)^2 + (a-s)) ≤ w := by
  let b := 1/(4*√(U+1))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := by
    have h : 1 ≤ √(U+1) := by
      simpa only [sqrt_one] using sqrt_le_sqrt (show 1 ≤ U+1 by linarith)
    rw [show b = _ from rfl,div_le_iff₀ (by positivity : 0 < 4*√(U+1))]
    linarith
  have hl : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [small_exp (lt_min hζ zero_lt_one),eventually_gt_atTop (0:ℕ),
    hl.eventually (eventually_ge_atTop 1),hl.eventually (eventually_ge_atTop (C/b^2))]
    with l hsmall hl' hlog hlarge
  let L := log l
  let η := 1/L^2
  have hL : 1 ≤ L := hlog
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ hL) |>.trans_eq (one_div_one)
  have h₁ : C*L ≤ (b*L)^2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hb)).mp (show C/b^2 ≤ L from hlarge)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right h hLp.le).trans_eq (by ring)
  intro a ha
  let d := a+η
  have hgap (s) (hs : s ∈ Icc 0 a) : η ≤ d-s := by unfold d; linarith only [hs.2]
  have hpos (s) (hs : s ∈ Icc 0 a) := hη.trans_le (hgap s hs)
  refine ⟨envelope L (b*L) d,speed L (b*L) d,
    fun s hs => (envelope_deriv (hpos s hs) _ _).continuousAt.continuousWithinAt,?_,?_⟩
  · intro s hs
    obtain ⟨w,hw,_⟩ := speed_deriv (hpos s hs) (mul_nonneg hb.le hLp.le) L
    exact hw.continuousAt.continuousWithinAt
  intro s hs
  have hp := hpos s hs
  have hlow : 1/(l:ℝ) ≤ envelope L (b*L) d s := by
    have hh : 2*(b*L)*√(d-s) ≤ L/2 := by
      refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show d-s ≤ U+1 by
        unfold d; linarith only [ha.2,hs.1,hη'])) (by positivity : 0 ≤ 2*(b*L))).trans_eq ?_
      unfold b
      field_simp
      <;> ring
    have he : 1/(l:ℝ) = exp (-L) := by
      unfold L
      rw [exp_neg,exp_log (by exact_mod_cast hl'),one_div]
    rw [he,envelope]
    exact exp_le_exp.mpr (by linarith only [hh])
  have hsmall' : L^2 * envelope L (b*L) d s ≤ min ζ 1 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (by positivity))) (sq_nonneg L)).trans hsmall
  have hu : 0 ≤ envelope L (b*L) d s := (exp_pos _).le
  refine ⟨hlow,?_,mul_nonneg (by positivity) hu,?_,envelope_deriv hp _ _,?_⟩
  · change _ ≤ ζ*(1/L^2)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_pos hLp),mul_comm]
    exact hsmall'.trans (min_le_left _ _)
  · have hsq : 1/L ≤ √(d-s) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,one_pow]
      exact hgap s hs
    have he : b*L/√(d-s) ≤ L^2 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans ?_
      rw [one_div,div_inv_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hLp.le hb') hLp.le
    exact (mul_le_mul_of_nonneg_right he hu).trans (hsmall'.trans (min_le_right _ _))
  · obtain ⟨w,hw,hle⟩ := speed_deriv hp (mul_nonneg hb.le hLp.le) L
    refine ⟨w,hw,?_⟩
    rw [show 1/(log l)^2+(a-s) = d-s by change η+(a-s) = (a+η)-s; ring]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hu) hp.le).trans hle

end ColdSheet.Three.Density.Track
