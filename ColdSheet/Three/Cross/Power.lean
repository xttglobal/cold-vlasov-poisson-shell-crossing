/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Term

/-! # Comparing the observation and source powers -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry
variable {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field}
  {w : Window} {f : ℝ → ℝ} {t ε b B B' r d : ℝ}

lemma weight_mono (h : LinearData K χ X Y U w f t ε b B B') :
    MonotoneOn (powerWeight w t f) (Icc (0:ℝ) 1) := by
  have hy := h.2.2.2.2.1
  letI : Nonempty (w.interval t) := ⟨⟨t,hy.1.1,le_rfl⟩⟩
  intro x hx y hy' hxy
  refine ciSup_le fun s => ?_
  have ha : 0 ≤ w.α s := hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 s s.property).1.1
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy ha) (abs_nonneg _)).trans
    (weight_bound h hy'.1 hy'.2 s.property)

lemma weight_meas (h : LinearData K χ X Y U w f t ε b B B') (p : E) :
    Measurable (fun z : ℝ × E => powerWeight w t f (td z.2 p)) := by
  let g := fun r : ℝ => powerWeight w t f (min 1 (max 0 r))
  have hb (r : ℝ) : min 1 (max 0 r) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hm : Monotone g := fun x y hxy =>
    weight_mono h (hb x) (hb y) (min_le_min le_rfl (max_le_max le_rfl hxy))
  have he : (fun z : ℝ × E => powerWeight w t f (td z.2 p)) =
      fun z : ℝ × E => g (td z.2 p) := by
    funext z
    dsimp only [g]
    rw [max_eq_right (td_nonneg _ _),min_eq_right (td_le_one _ _)]
  rw [he]
  exact hm.measurable.comp (source_dist_cont p).measurable

lemma weighted_power (h : LinearData K χ X Y U w f t ε b B B')
    (ha : w.aMax ≤ 1/4) (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1) :
    powerWeight w t f r * (d/r) ^ (1/3:ℝ) ≤
      powerWeight w t f d * (d/r) ^ (1/12:ℝ) := by
  have hy := h.2.2.2.2.1
  have hr0 := hd.trans_le hdr
  letI : Nonempty (w.interval t) := ⟨⟨t,hy.1.1,le_rfl⟩⟩
  have h1 : powerWeight w t f r ≤ powerWeight w t f d / (d/r)^(1/4:ℝ) := by
    refine ciSup_le fun s => (le_div_iff₀ (by positivity : 0 < (d/r)^(1/4:ℝ))).mpr ?_
    have ha' := (hy.2.2.2.2.2.2 s s.property).1.2.trans ha
    have hv := Real.rpow_le_rpow_of_exponent_ge (div_pos hd hr0) ((div_le_one hr0).mpr hdr) ha'
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ |f s| * r ^ w.α s)).trans ?_
    rw [mul_assoc,← Real.mul_rpow hr0.le (by positivity),mul_div_cancel₀ _ hr0.ne']
    exact weight_bound h hd.le (hdr.trans hr) s.property
  have h2 := (le_div_iff₀ (by positivity : 0 < (d/r)^(1/4:ℝ))).mp h1
  rw [show (1/3:ℝ) = 1/4+1/12 by norm_num, Real.rpow_add (div_pos hd hr0),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

lemma speedPoint (h : LinearData K χ X Y U w f t ε b B B')
    (ha : w.aMax ≤ 1/4) (hd : 0 < d) (hdr : d ≤ r) (hr : r ≤ 1) :
    speedCost w t f d r ≤ powerWeight w t f d + Λ w t f d * (d/r) ^ (1/12:ℝ) := by
  have hl := sub_nonneg.mpr ((Real.log_nonpos hd.le (hdr.trans hr)).trans zero_le_one)
  unfold speedCost
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (weighted_power h ha hd hdr hr) hl).trans_eq ?_)
  exact mul_right_comm _ _ _

lemma speed_integrable (hχ : Mollifier χ) (he : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B') (ha : w.aMax ≤ 1/4) (p : E)
    (hd : d ∈ Ioc (0:ℝ) 1) :
    Integrable (speedTerm χ ε Y w t f p d) (winMeasure w t) := by
  classical
  let g (z : ℝ × E) := speedCost w t f d (td z.2 p)
  have hm := (source_dist_cont p).measurable
  have hg : Measurable g := measurable_const.add
    (((weight_meas h p).mul ((measurable_const.div hm).pow_const (1/3:ℝ))).mul measurable_const)
  let S := {z : ℝ × E | d ≤ td z.2 p}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm
  have hb := bumpValue_integrable hχ he h.2.2.2.2.1 p
  have hP := powerWeight_nonneg w t f hd.1.le
  have hL := hP.trans (weight_le_Λ w t f hd.1.le hd.2)
  have hi := hb.abs.mul_bdd (c := powerWeight w t f d + Λ w t f d)
    (hg.indicator hs).aestronglyMeasurable (by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      have hr : d ≤ td z.2 p := hz
      have hr' := hd.1.trans_le hr
      have h₀ : 0 ≤ g z := add_nonneg hP (mul_nonneg
        (mul_nonneg (powerWeight_nonneg _ _ _ hr'.le) (Real.rpow_nonneg (div_nonneg hd.1.le hr'.le) _))
        (sub_nonneg.mpr ((Real.log_nonpos hd.1.le hd.2).trans zero_le_one)))
      rw [abs_of_nonneg h₀]
      exact (speedPoint h ha hd.1 hr (td_le_one _ _)).trans (add_le_add le_rfl
        (mul_le_of_le_one_right hL (Real.rpow_le_one (div_nonneg hd.1.le hr'.le)
          ((div_le_one hr').mpr hr) (by norm_num))))
    · rw [indicator_of_notMem hz,norm_zero]
      exact add_nonneg hP hL)
  exact hi.congr (Eventually.of_forall fun z => by
    change |bumpValue χ ε Y p z| * S.indicator g z =
      S.indicator (fun x => |bumpValue χ ε Y p x| * g x) z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,indicator_of_mem hz]
    · rw [indicator_of_notMem hz,mul_zero,indicator_of_notMem hz])

end ColdSheet.Three.Geometry
