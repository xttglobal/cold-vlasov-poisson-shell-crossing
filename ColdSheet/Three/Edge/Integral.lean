/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Sum
import ColdSheet.Three.Edge.Term

/-! From a pair of scalar estimates on each shell to a uniform bound. -/
noncomputable section
open Set Finset MeasureTheory Filter
open scoped Topology
namespace ColdSheet.Three.Geometry
open ColdSheet.Three.Limit (scale_pos scale_succ region region_meas region_sub)

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' L d R τ M C β : ℝ} {p q : E}

lemma weight_both (h : LinearData K χ X Y U w f t ε b B B') {s : ℝ} (hs : s ∈ w.interval t) :
    |f s| ≤ weightSup w t f ∧ |f s| ≤ t-s := by
  obtain ⟨_,_,_,_,hy,_,_,_,hf,hft,_⟩ := h
  have hb (u) (hu : u ∈ w.interval t) : |f u| ≤ t-u := by
    have h1 := hf.dist_le_mul u hu t (right_mem_Icc.mpr hy.1.1)
    rw [hft,dist_zero_right,Real.norm_eq_abs,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hu.2)] at h1
    simpa only [NNReal.coe_one,one_mul] using h1
  refine ⟨le_ciSup (f := fun u : w.interval t => |f u|) ?_ ⟨s,hs⟩,hb _ hs⟩
  exact ⟨t-w.start, forall_mem_range.mpr fun u => (hb _ u.property).trans
    (sub_le_sub_left u.property.1 _)⟩

lemma weight_between (h : LinearData K χ X Y U w f t ε b B B') (hlen : w.h ≤ 1) :
    weightSup w t f ∈ Icc (0:ℝ) 1 :=
  ⟨Real.iSup_nonneg fun _ => abs_nonneg _,h.2.2.2.2.2.2.2.2.2.2.trans hlen⟩

lemma sum_shell_integrals {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g ρ : Ω → ℝ} {a W : ℝ}
    (hC : 0 ≤ C) (hg : Integrable g μ) (hr : Measurable ρ) (hr' : ∀ z, ρ z ∈ Icc (0:ℝ) 1)
    (hz : ∀ z, ρ z = 0 → g z = 0)
    (hsum : ∀ m : ℕ, ∑ j ∈ range m, min W (d/scale j) * scale j ^ a ≤ L)
    (hshell : ∀ r ∈ Ioc (0:ℝ) 1, ∀ S : Set Ω, MeasurableSet S →
      (∀ z ∈ S, ρ z ∈ Icc (r/2) r) →
      (∫ z in S, g z ∂μ) ≤ C * (min W (d/r) * r^a)) :
    (∫ z, g z ∂μ) ≤ C * L := by
  have hv : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  have ht : Tendsto (fun j => ∫ z in region ρ j, g z ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_setIntegral_of_antitone (region_meas hr) (antitone_nat_of_succ_le (region_sub _))
      ⟨0,hg.integrableOn⟩
    have he : (∫ z in ⋂ j, region ρ j, g z ∂μ) = 0 := by
      refine (setIntegral_congr_fun (MeasurableSet.iInter (region_meas hr))
        (g := fun _ => (0:ℝ)) ?_).trans (by simp)
      intro z hmem
      exact hz z (le_antisymm
        (ge_of_tendsto hv (Eventually.of_forall fun i => mem_iInter.mp hmem i)) (hr' z).1)
    rwa [he] at hh
  have htel (m : ℕ) : (∫ z, g z ∂μ) = (∫ z in region ρ m, g z ∂μ) +
      ∑ j ∈ range m, ∫ z in region ρ j \ region ρ (j+1), g z ∂μ := by
    induction m with
    | zero =>
      have he : region ρ 0 = univ := eq_univ_of_forall fun z => by simpa [region,scale] using (hr' z).2
      rw [he,setIntegral_univ,Finset.range_zero,Finset.sum_empty,add_zero]
    | succ m ih =>
      rw [ih,Finset.sum_range_succ,setIntegral_sdiff (region_meas hr _) hg.integrableOn (region_sub ρ m)]
      ring
  have hh : (∫ z, g z ∂μ) ≤ 0 + C*L := by
    refine ge_of_tendsto (ht.add_const (C*L)) (Eventually.of_forall fun m => ?_)
    rw [htel m]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (hsum m) hC))
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => hshell _ ⟨scale_pos j,pow_le_one₀ (by norm_num) (by norm_num)⟩ _
      ((region_meas hr _).diff (region_meas hr _)) (fun z hz => ⟨?_,hz.1⟩)
    rw [← scale_succ]
    exact (not_le.mp hz.2).le
  rwa [zero_add] at hh

lemma endpoint_integral (hβ : 0 < β) :
    ∃ L : ℝ, 0 < L ∧ ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
    w.h ≤ 1 → β ≤ w.aMin → LinearData K χ X Y U w f t ε b B B' →
    ∀ (q : E) (d C : ℝ) (g : ℝ × E → ℝ), 0 < d → 0 ≤ C → Integrable g (winMeasure w t) →
    (∀ z, td z.2 q = 0 → g z = 0) →
    (∀ r ∈ Ioc (0:ℝ) 1, ∀ S : Set (ℝ × E), MeasurableSet S →
      (∀ z ∈ S, td z.2 q ∈ Icc (r/2) r) →
      (∫ z in S, g z ∂winMeasure w t) ≤ C * (min (weightSup w t f) (d/r) * r^w.α t)) →
    (∫ z, g z ∂winMeasure w t) ≤ C * L * (weightSup w t f^(1-w.aMax)*d^w.α t) := by
  obtain ⟨L,hL,h⟩ := edge_sum hβ
  refine ⟨L,hL,?_⟩
  intro w Y U f t ε b B B' hlen hb hdata q d C g hd hC hg hz hsh
  have hy := hdata.2.2.2.2.1
  have ha := (hy.2.2.2.2.2.2 t (right_mem_Icc.mpr hy.1.1)).1
  rw [mul_assoc C]
  exact sum_shell_integrals hC hg (source_dist_cont q).measurable
    (fun z => ⟨td_nonneg _ _,td_le_one _ _⟩) hz
    (h _ _ _ _ (hb.trans ha.1) ha.2 hy.2.2.2.2.1.le (weight_between hdata hlen) hd) hsh

end ColdSheet.Three.Geometry
