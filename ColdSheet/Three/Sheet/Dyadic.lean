/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Annuli
import ColdSheet.Three.Geometry.Measure
import ColdSheet.Three.Geometry.Distance

/-! # The logarithmic estimate in an invertible chart
On each shell the integrated error is bounded both by the displacement
and by the radius. Telescope the second bound below the splitting scale. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
open ColdSheet.Three.Limit ColdSheet.Three.Geometry
namespace ColdSheet.Three.Sheet

lemma dyadic_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)

private lemma cell_count (q : E) (n : ℕ) :
    dq.real (region (td q) n) ≤ (2 * scale n)^3 := by
  refine (measureReal_mono ?_).trans (box_bound q (scale_pos n))
  intro p hp i _
  apply Metric.mem_closedBall.mpr
  exact (circle_le_td p q i).trans ((td_comm p q).le.trans hp)

private lemma dyadic_shell {q : E} {g : E → ℝ} {B : ℝ} (n : ℕ)
    (hi : Integrable g dq) (hB : 0 ≤ B)
    (hb : ∀ p, 0 < td q p → td q p ≤ scale n → g p ≤ B / td q p ^ 3) :
    (∫ p in region (td q) n, g p ∂dq) - (∫ p in region (td q) (n+1), g p ∂dq) ≤ 64*B := by
  let S := region (td q) n \ region (td q) (n+1)
  have hm : Measurable (td q) := (continuous_td.comp (continuous_const.prodMk continuous_id)).measurable
  have hr := scale_pos n
  have hr' := scale_pos (n+1)
  have hs : MeasurableSet S := (region_meas hm n).diff (region_meas hm (n+1))
  have hp (p : E) (h : p ∈ S) : g p ≤ B / scale (n+1)^3 := by
    have hd : scale (n+1) < td q p := lt_of_not_ge h.2
    exact (hb p (hr'.trans hd) h.1).trans (div_le_div_of_nonneg_left hB (pow_pos hr' _)
      (pow_le_pow_left₀ hr'.le hd.le 3))
  rw [← setIntegral_sdiff (region_meas hm _) hi.integrableOn (region_sub _ n)]
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness)) hs hp).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono sdiff_subset).trans (cell_count q n))
    (by positivity : 0 ≤ B / scale (n+1)^3)).trans_eq ?_
  rw [scale_succ]
  field_simp
  ring

theorem dyadic_force {q : E} {g : E → ℝ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hi : Integrable g dq) (hz : ∀ p, td q p = 0 → g p = 0)
    (hb : ∀ p, 0 < td q p → g p ≤ C * min D (td q p) / td q p ^ 3) (n : ℕ) :
    (∫ p, g p ∂dq) ≤ 128*C * (scale n + n*D) := by
  let A := fun j => ∫ p in region (td q) j, g p ∂dq
  have hm : Measurable (td q) := (continuous_td.comp (continuous_const.prodMk continuous_id)).measurable
  have ht : Tendsto A atTop (𝓝 0) := by
    have hh := tendsto_setIntegral_of_antitone (region_meas hm) (antitone_nat_of_succ_le (region_sub _))
      ⟨0,hi.integrableOn⟩
    have he : (∫ p in ⋂ j, region (td q) j, g p ∂dq) = 0 := by
      refine (setIntegral_congr_fun (MeasurableSet.iInter (region_meas hm))
        (g := fun _ => (0:ℝ)) ?_).trans (by simp)
      intro p hp
      exact hz p (le_antisymm
        (ge_of_tendsto dyadic_zero (Eventually.of_forall fun i => mem_iInter.mp hp i))
        (td_nonneg _ _))
    rwa [he] at hh
  have hf (j : ℕ) : A 0 ≤ A j + 64*C*j*D := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs : A j - A (j+1) ≤ 64 * (C * D) := by
        refine dyadic_shell j hi (mul_nonneg hC hD) (fun p hp _ => (hb p hp).trans ?_)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hC) (pow_nonneg hp.le _)
      rw [Nat.cast_succ]
      linarith only [ih,hs]
  have hn : A n ≤ 128*C*scale n := by
    have hr (j : ℕ) (h : n ≤ j) : A n ≤ A j + 128*C*(scale n - scale j) := by
      induction h with
      | refl => simp
      | step h ih =>
        rename_i j
        have hs : A j - A (j+1) ≤ 64 * (C * scale j) := by
          refine dyadic_shell j hi (mul_nonneg hC (scale_pos j).le) (fun p hp hp' =>
            (hb p hp).trans ?_)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hp') hC) (pow_nonneg hp.le _)
        rw [scale_succ]
        linarith only [ih,hs]
    have hl := ht.add ((tendsto_const_nhds (x := 128*C)).mul
      ((tendsto_const_nhds (x := scale n)).sub dyadic_zero))
    simpa using ge_of_tendsto hl ((eventually_ge_atTop n).mono hr)
  have he : region (td q) 0 = univ := Set.eq_univ_of_forall fun p => by
    change td q p ≤ (2:ℝ)⁻¹ ^ 0
    simpa using td_le_one q p
  have he' : (∫ p, g p ∂dq) = A 0 := by simp only [A,he,setIntegral_univ]
  rw [he']
  linarith only [hf n, hn, mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n)) hD]

end ColdSheet.Three.Sheet
