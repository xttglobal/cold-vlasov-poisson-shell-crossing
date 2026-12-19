/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Shells
import ColdSheet.Three.Weak.Reference

/-! # The reference small-force estimate of §9.1

The shell calculation gives a square-integral decay of (3/5)^k at
radius 2^(-k-1), slightly stronger than the exponent 2/3 needed in §10.
-/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry Limit

theorem measurable_torusDist : Measurable (uncurry torusDist) := by
  have h := continuous_td.measurable.comp
    ((measurable_rep.comp measurable_fst).prodMk (measurable_rep.comp measurable_snd))
  simpa only [Function.comp_def,td,proj_rep,uncurry_def] using h

theorem measurable_nearKernel (b : ℝ) : Measurable (uncurry (nearKernel b)) :=
  Measurable.ite (measurableSet_le measurable_torusDist measurable_const)
    ((measurable_torusDist.pow_const 2).inv.ennreal_ofReal) measurable_const

theorem measurable_smallForce (b : ℝ) (ρ : Measure Torus) [SFinite ρ] :
    Measurable (smallForce b ρ) :=
  (measurable_nearKernel b).lintegral_prod_right'

variable {X : Sheet} {T D t : ℝ}

theorem near_shells (X : Sheet) (t : ℝ) (k : ℕ) (q p : E) :
    nearKernel (scale (k+1)) (proj (X.x t q)) (proj (X.x t p)) ≤
      ∑' n, (ballLabels X t q (n+1)).indicator (fun _ => shellCost k n) p := by
  let d := td (X.x t q) (X.x t p)
  change (if d ≤ scale (k+1) then ENNReal.ofReal ((d^2)⁻¹) else 0) ≤ _
  split
  next hd =>
    rcases (td_nonneg (X.x t q) (X.x t p)).eq_or_lt with hz | hp
    · rw [show d = 0 from hz.symm]
      simp
    obtain ⟨n,hkn,hn,hb⟩ := dyadic_index hp hd
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem (show p ∈ ballLabels X t q (n+1) from hn),
      shellCost,if_pos hkn]
    exact ENNReal.ofReal_le_ofReal hb
  next => exact zero_le

private lemma measurable_pair {α : Type*} [MeasurableSpace α] (k : E → E → ℝ)
    (hk : Measurable (fun z : E × E => k z.1 z.2)) {f g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => k (f x) (g x) :=
  hk.comp (hf.prodMk hg)

private lemma measurable_td {α : Type*} [MeasurableSpace α] {f g : α → E}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => td (f x) (g x) :=
  measurable_pair td continuous_td.measurable hf hg

private lemma measurable_ballLabels (hr : Regularity X (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (q : E) (n : ℕ) : MeasurableSet (ballLabels X t q n) :=
  measurableSet_le (measurable_td (measurable_const (a := X.x t q))
    (hr.2.1 t ht).continuous.measurable) measurable_const

private lemma sum_integral_indicators (f : E → ℝ≥0∞) (s : ℕ → Set E) (c : ℕ → ℝ≥0∞)
    (hs : ∀ n, MeasurableSet (s n))
    (hu : ∀ p, f p ≤ ∑' n, (s n).indicator (fun _ => c n) p) :
    (∫⁻ p, f p ∂dq) ≤ ∑' n, c n * dq (s n) := by
  refine (lintegral_mono (μ := dq) hu).trans_eq ?_
  rw [lintegral_tsum (f := fun n => (s n).indicator (fun _ => c n))
    (fun n => (measurable_const.indicator (hs n)).aemeasurable)]
  exact tsum_congr fun n => lintegral_indicator_const (hs n) (c n)

theorem smallForce_shells (hr : Regularity X (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (k : ℕ) (q : E) :
    smallForce (scale (k+1)) (spatial (law X t)) (proj (X.x t q)) ≤
      ∑' n, shell X T k q n t := by
  have hx : Measurable (fun q => proj (X.x t q)) :=
    (continuous_proj.comp (hr.2.1 _ ht).continuous).measurable
  rw [smallForce,spatial_law hr ht,lintegral_map
    ((measurable_nearKernel _).of_uncurry_left (x := proj (X.x t q))) hx]
  simp only [shell,clamp_eq ht]
  exact sum_integral_indicators _ (fun n => ballLabels X t q (n+1))
    (shellCost k) (fun n => measurable_ballLabels hr ht q (n+1)) (near_shells X t k q)

theorem smallEnergy_shells (hr : Regularity X (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (k : ℕ) :
    smallEnergy (scale (k+1)) (spatial (law X t)) ≤
      ∫⁻ q, (∑' n, shell X T k q n t)^2 ∂dq := by
  have hx : Measurable (fun q => proj (X.x t q)) :=
    (continuous_proj.comp (hr.2.1 _ ht).continuous).measurable
  haveI := law_prob hr ht
  haveI : IsProbabilityMeasure (spatial (law X t)) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have he : smallEnergy (scale (k+1)) (spatial (law X t)) =
      ∫⁻ q, (smallForce (scale (k+1)) (spatial (law X t)) (proj (X.x t q)))^2 ∂dq := by
    unfold smallEnergy
    conv_lhs => arg 1; rw [spatial_law hr ht]
    exact lintegral_map ((measurable_smallForce _ _).pow_const 2) hx
  rw [he]
  exact lintegral_mono fun q => pow_le_pow_left₀ zero_le (smallForce_shells hr ht k q) _

private lemma sections_measurable {α : Type*} [MeasurableSpace α] (s : α → Set E)
    (hs : MeasurableSet {z : α × E | z.2 ∈ s z.1}) : Measurable (fun a => dq (s a)) :=
  measurable_measure_prodMk_left (ν := dq) hs

private theorem measurable_ball_pair (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T)
    (n : ℕ) : Measurable (fun z : ℝ × E => dq (ballLabels X (clampTime T z.1) z.2 n)) := by
  have hx := (continuous_on_clamp hT (regularity_continuousOn_x hr)).measurable
  let a := fun z : (ℝ × E) × E => X.x (clampTime T z.1.1) z.1.2
  let b := fun z : (ℝ × E) × E => X.x (clampTime T z.1.1) z.2
  have ha : Measurable a := hx.comp measurable_fst
  have hb : Measurable b := hx.comp (measurable_fst.fst.prodMk measurable_snd)
  exact sections_measurable (fun z : ℝ × E => ballLabels X (clampTime T z.1) z.2 n)
    (measurableSet_le (measurable_td ha hb) (measurable_const (a := scale n)))

theorem measurable_shell_pair_one (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T)
    (k n : ℕ) : Measurable (fun z : ℝ × E => shell X T k z.2 n z.1) :=
  (measurable_ball_pair hr hT (n+1)).const_mul (shellCost k n)

theorem measurable_shell_pair (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T)
    (k : ℕ) : Measurable (fun z : ℝ × E => (∑' n, shell X T k z.2 n z.1)^2) := by
  have h : Measurable (fun z : ℝ × E => ∑' n, shell X T k z.2 n z.1) :=
    Measurable.tsum (f := fun n (z : ℝ × E) => shell X T k z.2 n z.1)
      (measurable_shell_pair_one hr hT k)
  exact h.pow_const 2

theorem smallForce_decay (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ k : ℕ,
      (∫⁻ t in Icc 0 T, smallEnergy (scale (k+1)) (spatial (law X t))) ≤
        ENNReal.ofReal ((3/5:ℝ)^k) * C := by
  obtain ⟨C,hC,hs⟩ := shell_bound hr hT hD hc
  refine ⟨C,hC,fun k => ?_⟩
  have hu : (∫⁻ t in Icc 0 T, smallEnergy (scale (k+1)) (spatial (law X t))) ≤
      ∫⁻ t in Icc 0 T, ∫⁻ q, (∑' n, shell X T k q n t)^2 ∂dq := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using smallEnergy_shells hr ht k
  rw [lintegral_lintegral_swap (f := fun t q => (∑' n, shell X T k q n t)^2)
    (measurable_shell_pair hr hT.le k).aemeasurable] at hu
  refine hu.trans ((lintegral_mono (hs k)).trans_eq ?_)
  rw [lintegral_const, measure_univ, mul_one]

theorem smallForce_finite (hr : Regularity X (Icc 0 T)) (hT : 0 < T)
    (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D) :
    (∫⁻ t in Icc 0 T, smallEnergy (1/2) (spatial (law X t))) < ∞ := by
  obtain ⟨C,hC,hh⟩ := smallForce_decay hr hT hD hc
  rw [show (1/2:ℝ) = scale (0+1) by norm_num [scale]]
  exact (hh 0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)

end ColdSheet.Three.Weak
