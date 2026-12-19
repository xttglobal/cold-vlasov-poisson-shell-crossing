/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.Consistency
import ColdSheet.Three.Sheet.Dyadic

/-! # Absolute inverse-square integrability from the space-time ball count
Truncate by the softened inverse square, retaining the convention that
the singular value itself is zero. Fatou needs no separate diagonal lemma. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open ColdSheet.Three.Limit
namespace ColdSheet.Three.Sheet

private lemma integrable_inverse {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {d : S → ℝ} {D : ℝ}
    (hd : Measurable d) (h0 : ∀ z, 0 ≤ d z) (h1 : ∀ z, d z ≤ 1) (hD : 0 ≤ D)
    (hc : ∀ n, μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3) :
    Integrable (fun z => (d z ^ 2)⁻¹) μ := by
  let f := fun (n : ℕ) (z : S) => min ((d z ^ 2)⁻¹) (((scale n + d z)^2)⁻¹)
  have hm (n : ℕ) : Measurable (f n) := by unfold f; fun_prop
  have hb (n : ℕ) (z : S) : ‖f n z‖ ≤ 1 / (scale n+d z)^2 := by
    have h : 0 ≤ f n z := le_min (inv_nonneg.mpr (sq_nonneg _)) (inv_nonneg.mpr (sq_nonneg _))
    rw [Real.norm_of_nonneg h,one_div]
    exact min_le_right _ _
  have hi (n : ℕ) : Integrable (f n) μ := by
    refine Integrable.of_bound (hm n).aestronglyMeasurable (1/scale n^2) ?_
    exact Eventually.of_forall fun z => (hb n z).trans (one_div_le_one_div_of_le
      (pow_pos (scale_pos n) _) (pow_le_pow_left₀ (scale_pos n).le
        (le_add_of_nonneg_right (h0 z)) _))
  have hl : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 ((d z ^ 2)⁻¹)) := by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : d z = 0
    · have he (n : ℕ) : f n z = 0 := by
        simp only [f,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,inv_zero,add_zero]
        exact min_eq_left (inv_nonneg.mpr (sq_nonneg _))
      simp only [he,hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,inv_zero]
      exact tendsto_const_nhds
    · have hh : Tendsto (fun n => scale n + d z) atTop (𝓝 (d z)) := by
        simpa using dyadic_zero.add_const (d z)
      have h := (tendsto_const_nhds (x := (d z ^ 2)⁻¹)).min ((hh.pow 2).inv₀ (pow_ne_zero 2 hz))
      rwa [min_self] at h
  have htop (n : ℕ) : (∫⁻ z, ‖f n z‖ₑ ∂μ) ≤ ENNReal.ofReal (tailCost D 1 0) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    apply ENNReal.ofReal_le_ofReal
    have h := square_tail hd h0 hD zero_le_one (scale_pos n) (hi n).norm (hb n) hc 0
    have he : region d 0 = univ := eq_univ_of_forall fun z => by
      change d z ≤ (2:ℝ)⁻¹ ^ 0
      simpa using h1 z
    rwa [he,setIntegral_univ] at h
  have hlim : (∫⁻ z, ‖(d z ^ 2)⁻¹‖ₑ ∂μ) ≤
      liminf (fun n => ∫⁻ z, ‖f n z‖ₑ ∂μ) atTop := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le' (f := fun n z => ‖f n z‖ₑ)
      (fun n => (hm n).aemeasurable.enorm))
    exact lintegral_congr_ae (hl.mono fun z hz => hz.enorm.liminf_eq.symm)
  exact ⟨((hd.pow_const (2:ℕ)).inv).aestronglyMeasurable,
    lt_of_le_of_lt hlim (lt_of_le_of_lt
      (liminf_le_of_frequently_le' (Eventually.of_forall htop).frequently) ENNReal.ofReal_lt_top)⟩

private lemma td_continuous {Z : Type*} [TopologicalSpace Z] {f g : Z → E}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => td (f z) (g z)) :=
  by
    unfold td torusDist
    refine Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)
    exact (((continuous_apply i).comp (continuous_proj.comp hf)).dist
      ((continuous_apply i).comp (continuous_proj.comp hg))).pow 2

private lemma clamp_cont {X : Sheet} {a b : ℝ} (hr : Regularity X (Icc a b))
    {r : ℝ → ℝ} (hr' : Continuous r) (hm : ∀ s, r s ∈ Icc a b) :
    Continuous (fun z : ℝ × E => X.x (r z.1) z.2) :=
  (regularity_continuousOn_x hr).comp_continuous
    ((hr'.comp continuous_fst).prodMk continuous_snd) (fun z => ⟨hm z.1,mem_univ _⟩)

theorem invSq_of_count {a b D : ℝ} {X : Sheet} (hab : a ≤ b) (hD : 0 ≤ D)
    (hr : Regularity X (Icc a b)) (hc : BallCount X (Icc a b) D) (q : E) :
    Integrable (invSq X q) (windowMeasure (Icc a b)) := by
  let r := fun s => max a (min s b)
  have hm (s : ℝ) : r s ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hr' : Continuous r := by unfold r; fun_prop
  let d := fun z : ℝ × E => td (X.x (r z.1) q) (X.x (r z.1) z.2)
  have hd : Continuous d := by
    have hp := clamp_cont hr hr' hm
    have hq : Continuous (fun z : ℝ × E => X.x (r z.1) q) :=
      hp.comp (show Continuous (fun z : ℝ × E => (z.1,q)) from
        continuous_fst.prodMk continuous_const)
    exact td_continuous hq hp
  let μ := (volume.restrict (Icc a b)).prod dq
  have he : ∀ᵐ z : ℝ × E ∂μ, d z = td (X.x z.1 q) (X.x z.1 z.2) := by
    have hs : ∀ᵐ z : ℝ × E ∂μ, z.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hs] with z hz
    unfold d r
    rw [min_eq_left hz.2,max_eq_right hz.1]
  have hcnt (n : ℕ) : μ.real (region d n) ≤ D * ((n:ℝ)+1) * scale n ^ 3 := by
    refine le_trans (le_of_eq ?_) (hc q n)
    apply congrArg ENNReal.toReal
    exact measure_congr (he.mono fun _ hz => congrArg (· ≤ scale n) hz)
  have hi := integrable_inverse hd.measurable (fun _ => td_nonneg _ _)
    (fun _ => td_le_one _ _) hD hcnt
  refine hi.congr ?_
  filter_upwards [he] with z hz
  rw [hz,invSq,separation,← Geometry.norm_wrap,← Geometry.norm_wrap,sub_zero]

end ColdSheet.Three.Sheet
