/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.GradedIntegral

/-! # Summing contact contributions in label annuli
For source radius below d the Hölder increment supplies (r/d)^β.
Above d every dyadic shell costs one unit.
-/
noncomputable section
open Set MeasureTheory Finset Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (scale_pos scale_succ region region_sub region_meas)

def capped (β d r : ℝ) := min 1 ((r/d)^β)

variable {β d r : ℝ}

lemma capped_nonneg (β : ℝ) (hd : 0 < d) (hr : 0 ≤ r) : 0 ≤ capped β d r := by
  unfold capped
  positivity

lemma capped_mono (hb : 0 < β) (hd : 0 < d) {s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) :
    capped β d r ≤ capped β d s :=
  min_le_min le_rfl (Real.rpow_le_rpow (div_nonneg hr hd.le)
    (div_le_div_of_nonneg_right h hd.le) hb.le)

lemma small_capped (hb : 0 < β) (hd : 0 < d) {a : ℝ} (hba : β ≤ a) (ha : a ≤ 1)
    (hr : 0 ≤ r) (hs : r ≤ 3*d) :
    r ^ a ≤ 3 * d ^ a * capped β d r := by
  have h₁ : r ^ a = d ^ a * (r/d)^a := by
    rw [Real.div_rpow hr hd.le,mul_div_cancel₀ _ (by positivity : d^a ≠ 0)]
  rcases lt_or_ge 0 r with hr'|hr'
  · rw [h₁,mul_comm (3:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total (r/d) 1 with h|h
    · have hle := Real.rpow_le_one (div_nonneg hr hd.le) h hb.le
      rw [capped,min_eq_right hle]
      exact (Real.rpow_le_rpow_of_exponent_ge (div_pos hr' hd) h hba).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    · rw [capped,min_eq_left (Real.one_le_rpow h hb.le),mul_one]
      exact (Real.rpow_le_self_of_one_le h ha).trans ((div_le_iff₀ hd).mpr hs)
  · rw [le_antisymm hr' hr,Real.zero_rpow (hb.trans_le hba).ne']
    exact mul_nonneg (by positivity) (capped_nonneg β hd le_rfl)

lemma capped_sum (hb : 0 < β) : ∃ H : ℝ, 0 < H ∧ ∀ d ∈ Ioc (0:ℝ) 1, ∀ m : ℕ,
    1 + ∑ j ∈ range m, capped β d (scale j) ≤ H * (1-Real.log d) := by
  let t := ((2:ℝ)⁻¹)^β
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2+(Real.log 2)⁻¹+(1-t)⁻¹,by have := sub_pos.mpr ht'; positivity,?_⟩
  intro d hd m
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hd.1 hd.2
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (n+1) < d at hn
  have hb₁ : (n:ℝ) ≤ -Real.log d * (Real.log 2)⁻¹ := by
    have hlog := Real.log_le_log hd.1 hn'
    rw [Real.log_pow,Real.log_inv] at hlog
    rw [← div_eq_mul_inv,le_div_iff₀ h₂]
    linarith only [hlog]
  let f (j : ℕ) := capped β d (scale j)
  have hmono : ∑ j ∈ range m, f j ≤ ∑ j ∈ range (n+1+m), f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => capped_nonneg _ hd.1 (scale_pos j).le)
  have hhead : ∑ j ∈ range (n+1), f j ≤ (n:ℝ)+1 := by
    refine (sum_le_sum (s := range (n+1)) (g := fun _ => (1:ℝ))
      (fun j _ => show f j ≤ 1 from min_le_left _ _)).trans_eq ?_
    simp
  have htail : ∑ j ∈ range m, f (n+1+j) ≤ (1-t)⁻¹ := by
    rw [← tsum_geometric_of_lt_one ht.le ht']
    refine le_trans ?_ ((summable_geometric_of_lt_one ht.le ht').sum_le_tsum (range m)
      (fun j _ => pow_nonneg ht.le j))
    refine sum_le_sum fun j _ => (min_le_right _ _).trans ?_
    have he : t ^ j = scale j ^ β := by
      unfold scale t
      rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num)]
    rw [he]
    have hle : scale (n+1+j) / d ≤ scale j := by
      rw [div_le_iff₀ hd.1,show scale (n+1+j) = scale (n+1)*scale j from pow_add _ _ _,mul_comm]
      exact mul_le_mul_of_nonneg_left hn.le (scale_pos j).le
    exact Real.rpow_le_rpow (div_nonneg (scale_pos _).le hd.1.le) hle hb.le
  rw [sum_range_add] at hmono
  have h0 : 0 ≤ (1-t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht'.le)
  have hlog := Real.log_nonpos hd.1.le hd.2
  refine (add_le_add_right (hmono.trans (add_le_add hhead htail)) _).trans ?_
  linarith only [hb₁,hlog,inv_pos.mpr h₂,mul_nonpos_of_nonneg_of_nonpos h0 hlog]

end ColdSheet.Three.Geometry
