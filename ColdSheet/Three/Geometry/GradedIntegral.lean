/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Graded

/-! # The weighted inverse-cube integral -/
noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (scale_pos scale_succ region region_meas region_sub)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {d β D ε : ℝ} {h : Ω → ℝ}

lemma graded_nonneg (β : ℝ) (hd : 0 < d) {x : ℝ} (hx : 0 < x) : 0 ≤ graded β d x := by
  unfold graded
  positivity

lemma graded_integrable (hβ : 0 < β) (hd : 0 < d) (hε : 0 < ε)
    (hm : Measurable h) (hh : ∀ x, ε ≤ h x) :
    Integrable (fun x => graded β d (h x)) μ := by
  have hmeas : Measurable (fun x => graded β d (h x)) := by
    unfold graded
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable (1/ε^3) ?_
  refine Eventually.of_forall fun x => ?_
  have hx := hε.trans_le (hh x)
  have he : min (h x/d) (d/h x) ≤ 1 := by
    rcases le_total (h x) d with hl|hl
    · exact (min_le_left _ _).trans ((div_le_one hd).mpr hl)
    · exact (min_le_right _ _).trans ((div_le_one hx).mpr hl)
  rw [Real.norm_eq_abs,abs_of_nonneg (graded_nonneg β hd hx)]
  exact div_le_div₀ zero_le_one (Real.rpow_le_one (by positivity) he hβ.le)
    (pow_pos hε _) (pow_le_pow_left₀ hε.le (hh _) _)

lemma graded_step (hD : 0 < D) (hb : 0 < β) (hb1 : β ≤ 1) (hε : 0 < ε)
    (hm : Measurable h) (hh : ∀ x, ε ≤ h x)
    (hc : ∀ j, μ.real (region h j) ≤ D * ((j:ℝ)+1) * scale j^3)
    {n : ℕ} (hd : d ∈ Icc (scale n/2) (scale n)) (j : ℕ) :
    (∫ x in region h j \ region h (j+1), graded β d (h x) ∂μ) ≤
      16*D*(((j:ℝ)+1)*(((2:ℝ)⁻¹)^β)^((j:ℤ)-n).natAbs) := by
  have hi := graded_integrable (μ := μ) hb ((half_pos (scale_pos n)).trans_le hd.1) hε hm hh
  have hpos := scale_pos j
  let t := ((2:ℝ)⁻¹)^β
  let L := 2*t^((j:ℤ)-n).natAbs / (scale j/2)^3
  have hL : 0 ≤ L := by unfold L t; positivity
  have hbound (x) (hx : x ∈ region h j \ region h (j+1)) : graded β d (h x) ≤ L := by
    refine graded_shell hb hb1 hd ⟨?_,hx.1⟩
    rw [← scale_succ]
    exact (not_le.mp hx.2).le
  have hset := (region_meas hm j).diff (region_meas hm (j+1))
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const (by finiteness)) hset hbound).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono sdiff_subset).trans (hc j)) hL).trans_eq ?_
  unfold L t
  field_simp
  ring

lemma graded_sum (hD : 0 < D) (hb : 0 < β) (hb1 : β ≤ 1) (hε : 0 < ε)
    (hm : Measurable h) (hh : ∀ x, ε ≤ h x) (hh1 : ∀ x, h x ≤ 1)
    (hc : ∀ j, μ.real (region h j) ≤ D * ((j:ℝ)+1) * scale j^3)
    {n : ℕ} (hd : d ∈ Icc (scale n/2) (scale n)) :
    (∫ x, graded β d (h x) ∂μ) ≤
      16*D*(((n:ℝ)+1)*∑' k : ℤ, geomCost (((2:ℝ)⁻¹)^β) k) := by
  let g := fun x => graded β d (h x)
  have hi : Integrable g μ := graded_integrable hb ((half_pos (scale_pos n)).trans_le hd.1) hε hm hh
  have htel (m : ℕ) : (∫ x, g x ∂μ) = (∫ x in region h m, g x ∂μ) +
      ∑ j ∈ range m, ∫ x in region h j \ region h (j+1), g x ∂μ := by
    induction m with
    | zero =>
      have he : region h 0 = univ := eq_univ_of_forall fun z => by simpa [region,scale] using hh1 z
      rw [he,setIntegral_univ,Finset.range_zero,Finset.sum_empty,add_zero]
    | succ m ih =>
      rw [ih,Finset.sum_range_succ,setIntegral_sdiff (region_meas hm _) hi.integrableOn (region_sub h m)]
      ring
  have hv : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨m,hm'⟩ := (hv.eventually (gt_mem_nhds hε)).exists
  have he : region h m = ∅ := eq_empty_of_forall_notMem fun x hx => (hm'.not_ge ((hh x).trans hx))
  let t := ((2:ℝ)⁻¹)^β
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb
  change (∫ x, g x ∂μ) ≤ _
  rw [htel m,he,setIntegral_empty,zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_bound ht ht1 n m) (by positivity : 0 ≤ 16*D))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => graded_step hD hb hb1 hε hm hh hc hd j

theorem graded_integral (hD : 0 < D) (hb : 0 < β) (hb1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (ℝ × E)) [IsFiniteMeasure μ], ∀ d ε, d ∈ Ioc (0:ℝ) 1 → 0 < ε →
      ∀ h : ℝ × E → ℝ, Measurable h → (∀ x, ε ≤ h x) → (∀ x, h x ≤ 1) →
      (∀ j, μ.real (region h j) ≤ D * ((j:ℝ)+1) * scale j^3) →
      (∫ x, graded β d (h x) ∂μ) ≤ C * (1-Real.log d) := by
  let T := ∑' k : ℤ, geomCost (((2:ℝ)⁻¹)^β) k
  have hT : 0 ≤ T := tsum_nonneg fun k => by unfold geomCost; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨16*D*(2+(Real.log 2)⁻¹)*(T+1),by positivity,?_⟩
  intro μ _ d ε hd hε h hm hh hh1 hc
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hd.1 hd.2
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (n+1) < d at hn
  rw [scale_succ] at hn
  have hlog := Real.log_le_log hd.1 hn'
  rw [Real.log_pow,Real.log_inv] at hlog
  have hle : (n:ℝ)+1 ≤ (2+(Real.log 2)⁻¹)*(1-Real.log d) := by
    have h : (n:ℝ) ≤ -Real.log d * (Real.log 2)⁻¹ :=
      by rw [← div_eq_mul_inv,le_div_iff₀ h2]; linarith only [hlog]
    linarith only [h,inv_pos.mpr h2,Real.log_nonpos hd.1.le hd.2]
  refine (graded_sum hD hb hb1 hε hm hh hh1 hc (n := n) (d := d) ⟨hn.le,hn'⟩).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hle (le_add_of_nonneg_right zero_le_one)
    hT ((show (0:ℝ) ≤ n+1 by positivity).trans hle)) (show 0 ≤ 16*D by positivity)).trans_eq ?_
  ring

end ColdSheet.Three.Geometry
