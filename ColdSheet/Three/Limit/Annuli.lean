/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Counting
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Two consequences of one space-time count

For the inverse square use a telescoping majorant that tends to zero. For the
inverse cube bound the cost of every shell by the cost at the last scale.
The argument stops at the softening, so there is no exceptional diagonal. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ColdSheet.Three.Limit
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {d g : α → ℝ} {D C ε : ℝ}

lemma scale_pos (n : ℕ) : 0 < scale n := pow_pos (inv_pos.mpr zero_lt_two) _
lemma scale_succ (n : ℕ) : scale (n+1) = scale n / 2 := by
  simp only [scale,pow_succ,div_eq_mul_inv]

def region (d : α → ℝ) (n : ℕ) := {z | d z ≤ scale n}
lemma region_meas (hd : Measurable d) (n : ℕ) : MeasurableSet (region d n) :=
  measurableSet_le hd measurable_const
lemma region_sub (d : α → ℝ) (n : ℕ) : region d (n+1) ⊆ region d n := by
  intro z hz
  change d z ≤ scale n
  apply le_trans (show d z ≤ scale (n+1) from hz)
  rw [scale_succ]; exact half_le_self (scale_pos n).le

/-- Pay a cost at each step of the nested balls. At the bottom the
same bound applies to the whole remaining ball. -/
private theorem descend (hd : Measurable d) (hg : Integrable g μ) (m : ℕ)
    (b : ℕ → ℝ)
    (hend : (∫ z in region d m, g z ∂μ) ≤ b m)
    (hstep : ∀ n < m, (∫ z in region d n \ region d (n+1), g z ∂μ) ≤ b n - b (n+1)) :
    ∀ n ≤ m, (∫ z in region d n, g z ∂μ) ≤ b n := by
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self => exact hend
  | of_succ n hn ih =>
    have h := hstep n hn
    rw [setIntegral_sdiff (region_meas hd _) hg.integrableOn (region_sub d n)] at h
    linarith only [h, ih]

private theorem shell {p : ℕ} (hC : 0 ≤ C) (hg : Integrable g μ)
    (hbound : ∀ z, g z ≤ C / (ε + d z)^p)
    (hcount : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3)
    (n : ℕ) {S : Set α} (hS : MeasurableSet S) (hsub : S ⊆ region d n)
    (hlo : ∀ z ∈ S, scale n/2 ≤ ε + d z) :
    (∫ z in S, g z ∂μ) ≤ D * ((n:ℝ)+1) * scale n ^ 3 * (C / (scale n/2)^p) := by
  have hs := half_pos (scale_pos n)
  have ha : ∀ z ∈ S, g z ≤ C / (scale n / 2)^p := fun z hz => (hbound z).trans
    (div_le_div_of_nonneg_left hC (pow_pos hs _) (pow_le_pow_left₀ hs.le (hlo z hz) p))
  refine (setIntegral_mono_on hg.integrableOn (integrableOn_const (by finiteness)) hS ha).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((measureReal_mono hsub).trans (hcount n))
    (div_nonneg hC (pow_nonneg hs.le _))

/-- Telescope all inverse-square contributions from scale n down. -/
def tailCost (D C : ℝ) (n : ℕ) := 4*D*C*(2*(n:ℝ)+4)*scale n

theorem tailCost_zero (D C : ℝ) : Tendsto (tailCost D C) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)*scale n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  have hb : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  have h := ((ha.const_mul 2).add (hb.const_mul 4)).const_mul (4*D*C)
  unfold tailCost
  simpa only [mul_zero,add_zero,add_mul,mul_assoc] using h

theorem square_tail (hd : Measurable d) (hd0 : ∀ z, 0 ≤ d z)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) (hg : Integrable g μ)
    (hbound : ∀ z, g z ≤ C / (ε + d z)^2)
    (hcount : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3) (n : ℕ) :
    (∫ z in region d n, g z ∂μ) ≤ tailCost D C n := by
  have h0 : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨m,hm,hsm⟩ := ((eventually_ge_atTop n).and (h0.eventually (gt_mem_nhds hε))).exists
  have hdiff (j : ℕ) : D * ((j:ℝ)+1) * scale j ^ 3 * (C / (scale j/2)^2) =
      tailCost D C j - tailCost D C (j+1) := by
    have hj := scale_pos j
    rw [tailCost,tailCost,scale_succ,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  apply descend hd hg m (tailCost D C) _ _ n hm
  · refine (shell hC hg hbound hcount m (region_meas hd _) Subset.rfl ?_).trans ?_
    · exact fun z _ => (half_le_self (scale_pos _).le).trans
        (hsm.le.trans (le_add_of_nonneg_right (hd0 z)))
    · rw [hdiff]
      exact sub_le_self _ (by unfold tailCost; have := scale_pos (m+1); positivity)
  · intro j _
    rw [← hdiff]
    refine shell hC hg hbound hcount j ((region_meas hd _).diff (region_meas hd _))
      sdiff_subset ?_
    intro z hz
    rw [← scale_succ]
    exact (not_le.mp hz.2).le.trans (le_add_of_nonneg_left hε.le)

theorem cube_log (hd : Measurable d) (hd0 : ∀ z, 0 ≤ d z) (hd1 : ∀ z, d z ≤ 1)
    (hD : 0 ≤ D) (hε : ε ∈ Ioc (0:ℝ) 1) (hg : Integrable g μ)
    (hbound : ∀ z, g z ≤ 1 / (ε + d z)^3)
    (hcount : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3) :
    (∫ z, g z ∂μ) ≤ 8*D*(2+(Real.log 2)⁻¹)^2 * (1-Real.log ε)^2 := by
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one hε.1 hε.2
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (m+1) < ε at hm
  let b := fun n : ℕ => 8*D*((m:ℝ)+2)*((m:ℝ)+2-n)
  have hdiff (j : ℕ) (hj : j ≤ m+1) :
      D*((j:ℝ)+1)*scale j ^ 3*(1/(scale j/2)^3) ≤ 8*D*((m:ℝ)+2) := by
    have hp := scale_pos j
    have h : (j:ℝ) ≤ m + 1 := by exact_mod_cast hj
    calc
      _ = 8*D*((j:ℝ)+1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb : ∀ n ≤ m+1, (∫ z in region d n, g z ∂μ) ≤ b n := by
    apply descend hd hg
    · refine (shell zero_le_one hg hbound hcount _ (region_meas hd _) Subset.rfl ?_).trans
        ((hdiff _ le_rfl).trans_eq ?_)
      · exact fun z _ => (half_le_self (scale_pos _).le).trans
          (hm.le.trans (le_add_of_nonneg_right (hd0 z)))
      · simp only [b,Nat.cast_add,Nat.cast_one]; ring
    · intro j hj
      refine (shell zero_le_one hg hbound hcount j
        ((region_meas hd _).diff (region_meas hd _)) sdiff_subset ?_).trans
          ((hdiff _ hj.le).trans_eq ?_)
      · intro z hz
        rw [← scale_succ]
        exact (not_le.mp hz.2).le.trans (le_add_of_nonneg_left hε.1.le)
      · simp only [b,Nat.cast_add,Nat.cast_one]; ring
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log hε.1 hm'
  rw [Real.log_pow,Real.log_inv] at hlog
  have hle : (m:ℝ)+2 ≤ (2+(Real.log 2)⁻¹)*(1-Real.log ε) := by
    have he := Real.log_nonpos hε.1.le hε.2
    have h : (m:ℝ) ≤ -Real.log ε * (Real.log 2)⁻¹ :=
      by rw [← div_eq_mul_inv,le_div_iff₀ h2]; linarith
    linarith [inv_pos.mpr h2]
  have hall : region d 0 = univ := eq_univ_of_forall fun z => by simpa [region,scale] using hd1 z
  have h := hb 0 (Nat.zero_le _)
  rw [hall,setIntegral_univ] at h
  refine h.trans ?_
  simp only [b,Nat.cast_zero,sub_zero]
  calc
    _ = 8*D*((m:ℝ)+2)^2 := by ring
    _ ≤ 8*D*((2+(Real.log 2)⁻¹)*(1-Real.log ε))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) (by positivity)
    _ = _ := by ring

end ColdSheet.Three.Limit
