/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.WaveTime
import ColdSheet.Three.Density.FluxCost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Displacement on the shrinking terminal interval of the short wave

Use the square-root of its length twice. The first absorbs the frequency
logarithm, the second makes even the logarithmic singularity small. -/
noncomputable section
open Filter Real Set
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

variable {Γ φ : Potential} {K : Field} {Y : Sheet} {M C L a t T κ α B : ℝ}

lemma small_log_tail {D e : ℝ} (hC : 0 < C) (_hD : 0 < D) (he : 0 < e) (k : ℝ) :
    ∀ᶠ l : ℕ in atTop, ∀ s : ℝ, 0 < s → s ≤ D/(log l)^2 →
      C*log l*(s*(1+|log k|+|log s|+2)) < e := by
  have ht : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (Real.continuous_sqrt.continuousWithinAt (s := Ioi 0) (x := 0))
  have hl : Tendsto (fun s : ℝ => |log s * √s|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,abs_zero] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).abs
  have hm := ((ht.const_mul (3+|log k|)).add hl).const_mul (C*√D)
  simp only [mul_zero,add_zero] at hm
  obtain ⟨δ,hδ,hstep⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hm.eventually (gt_mem_nhds he))
  have hlog : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun l : ℕ => (log l)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hlog
  filter_upwards [hs.eventually (eventually_gt_atTop (D/δ)),hlog.eventually (eventually_gt_atTop 0)]
    with l hlarge hpos
  intro s h₀ h₁
  have h₂ : s < δ := h₁.trans_lt ((div_lt_iff₀ (sq_pos_of_pos hpos)).mpr
    (((div_lt_iff₀ hδ).mp hlarge).trans_eq (mul_comm _ _)))
  have h₃ : log l * √s ≤ √D := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt h₀.le,mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hpos)).mp h₁
  have hh : C*√D*((3+|log k|)*√s + |log s * √s|) < e := hstep ⟨h₀,h₂⟩
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hh
  refine lt_of_le_of_lt ?_ hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ hC.le) (by positivity))
  have hs' := sq_sqrt h₀.le
  linear_combination -C * log l * (3+|log k|+|log s|) * hs'

lemma log_tail_bound (hk : 0 < κ) {s : ℝ} (hs : s ∈ Ico a t) :
    1 + |log (κ*(t-s))| ≤ 1+|log κ|+|log (t-a)| + log (t-a) - log (t-s) := by
  have hp := sub_pos.mpr hs.2
  have hle := log_le_log hp (sub_le_sub_left hs.1 t)
  rw [log_mul hk.ne' hp.ne']
  have h : |log (t-s)| ≤ |log (t-a)| + (log (t-a)-log (t-s)) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (by simpa only [sub_sub_cancel,sub_zero,zero_sub,abs_neg] using abs_sub_le (log (t-a)) 0 (log (t-a)-log (t-s)))
  linarith only [h,abs_add_le (log κ) (log (t-s))]

theorem terminal_force (hg : IsGreen Γ K) (hm : 0 < M) (hk : 0 < κ)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 1 ≤ B) :
    ∃ C : ℝ, M ≤ C ∧ ∀ {φ : Potential} {Y : Sheet} {T t a L : ℝ},
      Classical K φ Y (Ico 0 T) → 0 < a → t ∈ Ico a T → 1 ≤ L →
      (∀ q, ‖DV Y a q‖ ≤ M) →
      (∀ s ∈ Ico 0 t, ∀ q, ‖A Y s q‖ ≤ M ∧ κ*(t-s) ≤ J Y s q) →
      (∀ s ∈ Ico 0 t, HolderBound (A Y s) α (exp (B*L))) →
      ∀ q, ‖A Y t q - A Y a q‖ ≤ C*L*((t-a)*(1+|log κ|+|log (t-a)|+2)) := by
  obtain ⟨P,hP,hcost⟩ := tidal_cost hg hm hα
  let C := max M (P*B*M/κ)
  have hC : M ≤ C := le_max_left _ _
  have hc := hm.trans_le hC
  refine ⟨C,hC,?_⟩
  intro φ Y T t a L hY ha ht hL h₀ hb hh q
  have hl := zero_lt_one.trans_le hL
  have hl' : 1 ≤ B*L := one_le_mul_of_one_le_of_one_le hB hL
  refine prefix_displacement hY ha ht (mul_pos hc hl).le (by positivity) q
    ((h₀ q).trans (hC.trans (le_mul_of_one_le_right hc.le hL))) ?_
  intro s hs
  have hs' : s ∈ Ico 0 t := ⟨ha.le.trans hs.1,hs.2⟩
  have hs'' : s ∈ Ico 0 T := ⟨hs'.1,hs'.2.trans ht.2⟩
  have hτ := sub_pos.mpr hs.2
  have hy := (hY.1.2.1 _ hs'').1
  have hsm := slice_smooth hY.1.2.2.1 hs''
  have hpos : ∀ p, 0 < jac (Y.x s) p := hY.2 s hs''
  have hj := hy.bijective hsm hpos
  have hdiff := convolution_hasFDeriv hg (hy.rho_periodic hj) (rho_smooth hsm hpos hj) (Y.x s q)
  have h := hcost _ _ (exp_le_exp.mpr hl') (mul_pos hk hτ) _ hy hsm
    (hb s hs') (hh s hs') (Y.x s q)
  rw [log_exp] at h
  have hu := (le_add_of_nonneg_left (inv_pos.mpr (mul_pos hk hτ)).le).trans h
  rw [force_convolution hg hy hsm hpos hj,fderiv_comp q hdiff.differentiableAt
    (hsm.differentiable (by simp) _)]
  refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hu (hb s hs' q).1 (norm_nonneg _) ((norm_nonneg _).trans hu))) hτ.le).trans ?_
  have hu' : P*B*M/κ ≤ C := le_max_right _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_right hu' hl.le) (log_tail_bound hk hs) (by positivity) (by positivity))
  field_simp

end ColdSheet.Three.Density
