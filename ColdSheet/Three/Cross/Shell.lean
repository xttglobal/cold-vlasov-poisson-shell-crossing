/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term

/-! # Summing the gain from source scales larger than the observation gap -/
noncomputable section
open MeasureTheory Filter Set Finset
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (region region_sub region_meas scale_pos scale_succ)
variable {d r ε D A : ℝ}

def shellRatio := ((2:ℝ)⁻¹)^((1:ℝ)/12)
def shellTotal := 16 * (1+∑' k : ℤ, geomCost shellRatio k)

lemma shellTotal_pos : 0 < shellTotal := by
  have hn : 0 ≤ ∑' k : ℤ, geomCost shellRatio k := tsum_nonneg fun k => by
    unfold geomCost shellRatio
    positivity
  unfold shellTotal
  positivity

lemma shell_gain {j n : ℕ} (hd : d ∈ Icc (scale n/2) (scale n))
    (hr : r ∈ Icc (scale j/2) (scale j)) (hdr : d ≤ r) :
    (d/r)^((1:ℝ)/12) ≤ 16 * geomCost shellRatio ((j:ℤ)-n) := by
  have hd0 := (half_pos (scale_pos n)).trans_le hd.1
  have hr0 := (half_pos (scale_pos j)).trans_le hr.1
  have hh := graded_shell (by norm_num : 0 < (1:ℝ)/12) (by norm_num) hd hr
  unfold graded at hh
  rw [min_eq_right (((div_le_one hr0).mpr hdr).trans ((one_le_div hd0).mpr hdr))] at hh
  have hs := scale_pos j
  have ht : 0 < shellRatio := by unfold shellRatio; positivity
  let k := (j:ℤ)-n
  have hle := (div_le_iff₀ (pow_pos hr0 3)).mp hh
  refine hle.trans ?_
  change 2 * shellRatio ^ k.natAbs / (scale j/2)^3 * r^3 ≤ 16 * geomCost shellRatio k
  calc
    _ ≤ 2 * shellRatio ^ k.natAbs / (scale j/2)^3 * scale j^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr.2 3) (by positivity)
    _ = 16 * shellRatio ^ k.natAbs := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity : 0 ≤ shellRatio ^ k.natAbs)
        (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by norm_num)

theorem decay_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g r : Ω → ℝ} (hd : d ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hg : Integrable g μ) (hr : Measurable r) (hr1 : ∀ z, r z ≤ 1)
    (hb : ∀ᵐ z ∂μ, g z ≠ 0 → d ≤ r z ∧ g z ≤ A / ε^3 * (d/r z)^((1:ℝ)/12))
    (hcount : ∀ R ∈ Ioc (0:ℝ) 1, ∃ T, μ.real T ≤ D * ε^3 ∧
      ∀ᵐ z ∂μ, r z ∈ Icc (R/2) R → g z ≠ 0 → z ∈ T) :
    (∫ z, g z ∂μ) ≤ shellTotal * D * A := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one hd.1 hd.2
    (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  change scale (n+1) < d at hn
  have hdn : d ∈ Icc (scale n/2) (scale n) := ⟨by rw [← scale_succ]; exact hn.le,hn'⟩
  have htel (k : ℕ) : (∫ z, g z ∂μ) = (∫ z in region r k, g z ∂μ) +
      ∑ j ∈ range k, ∫ z in region r j \ region r (j+1), g z ∂μ := by
    induction k with
    | zero =>
      have hu : region r 0 = univ := eq_univ_of_forall fun z => by simpa [region,scale] using hr1 z
      rw [hu,setIntegral_univ,Finset.range_zero,Finset.sum_empty,add_zero]
    | succ k ih =>
      rw [ih,Finset.sum_range_succ,setIntegral_sdiff (region_meas hr _) hg.integrableOn (region_sub r k)]
      ring
  have hz : (∫ z in region r (n+1), g z ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (region_meas hr _),ae_restrict_of_ae hb] with z hz h
    exact Classical.byContradiction fun h' => hn.not_ge ((h h').1.trans hz)
  rw [htel (n+1),hz,zero_add]
  let f := fun j : ℕ => (j:ℤ)-n
  have ht : 0 < shellRatio := by unfold shellRatio; positivity
  have ht1 : shellRatio < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hv (k : ℤ) : 0 ≤ geomCost shellRatio k := by unfold geomCost; positivity
  have hsum : ∑ j ∈ range (n+1), geomCost shellRatio (f j) ≤
      ∑' k : ℤ, geomCost shellRatio k := by
    have hf : Function.Injective f := fun i j hij => by unfold f at hij; omega
    rw [← Finset.sum_image (f := geomCost shellRatio) (hf.injOn (s := ↑(range (n+1))))]
    exact (geom_summable ht ht1).sum_le_tsum _ (fun k _ => hv k)
  refine le_trans (b := (D*A*16)*∑ j ∈ range (n+1), geomCost shellRatio (f j)) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨T,hT,hmem⟩ := hcount (scale j) ⟨scale_pos _,pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hpos : 0 ≤ A/ε^3 * (16 * geomCost shellRatio (f j)) :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hv _))
    refine (on_support (T := T) ((region_meas hr j).diff (region_meas hr (j+1))) hg hpos ?_).trans ?_
    · filter_upwards [hb,hmem] with z hbound hmem' hreg
      have hreg' : r z ∈ Icc (scale j/2) (scale j) :=
        ⟨by rw [← scale_succ]; exact (not_le.mp hreg.2).le,hreg.1⟩
      refine ⟨?_,hmem' hreg'⟩
      by_cases h0 : g z = 0
      · exact h0.trans_le hpos
      exact (hbound h0).2.trans (mul_le_mul_of_nonneg_left
        (shell_gain hdn hreg' (hbound h0).1) (by positivity))
    · refine (mul_le_mul_of_nonneg_right hT hpos).trans_eq ?_
      field_simp
      <;> ring
  · refine (mul_le_mul_of_nonneg_left (hsum.trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity : 0 ≤ D*A*16)).trans_eq ?_
    unfold shellTotal
    ring

end ColdSheet.Three.Geometry
