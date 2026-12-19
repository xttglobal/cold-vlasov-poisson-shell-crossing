/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.CountForce
import ColdSheet.Three.Before.Anchor
import ColdSheet.Three.Density.LocalIntegral
import ColdSheet.Three.Geometry.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Counting source labels without charts -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff
namespace ColdSheet.Three.BeforeTime
open Geometry

variable {a ε T τ c j : ℝ} {Y : Field}

lemma negative_moment (ha : -3 < a) :
    Integrable (fun z => td z 0 ^ a) dq ∧ ∀ᵐ z ∂dq, 0 < td z 0 := by
  let f := fun z : E => td z 0 ^ a
  have hp : Periodic3 f := by intro p q he; simp only [f,td,he]
  have hm : Measurable f := (continuous_td.comp
    (continuous_id.prodMk (continuous_const (y := (0:E))))).measurable.pow_const a
  have hloc : LocallyIntegrable (fun z : E => ‖z‖^a) := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := -a) (by simp [E])
    · rw [show Module.finrank ℝ E = 3 by simp [E],Nat.cast_ofNat]
      linarith
    · exact Eventually.of_forall fun z => by
        rw [neg_neg,one_mul,Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    · exact (measurable_id.norm.pow_const a).aestronglyMeasurable
  let b := fun _ : Fin 3 => -(1:ℝ)/2
  let S : Set E := WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (b i) (b i + 1))
  let μ := (volume : Measure E).restrict S
  have hS : MeasurableSet S := (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable
  have hs (z : E) (hz : z ∈ S) : td z 0 = ‖z‖ := by
    rw [td,proj_zero,EuclideanSpace.norm_eq,torusDist]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.zero_apply,dist_zero_right,Real.norm_eq_abs]
    apply congrArg (· ^ 2)
    apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    have h : z i ∈ Ico (-(1:ℝ)/2) (-1/2+1) := hz i (mem_univ i)
    rw [abs_one]
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hpres : MeasurePreserving (rep ∘ proj) μ dq :=
    (show MeasurePreserving rep torusVolume dq from ⟨measurable_rep,rfl⟩).comp
      (Density.measurePreserving_box b)
  have htd (z) : td (rep (proj z)) 0 = td z 0 := by rw [td,proj_rep]; rfl
  constructor
  · apply (hpres.integrable_comp hm.aestronglyMeasurable).mp
    have hi := (hloc.integrableOn_isCompact (isCompact_closedBall (0:E) 1)).mono_set
      (show S ⊆ Metric.closedBall 0 1 from fun z hz => mem_closedBall_zero_iff.mpr
        ((hs z hz).symm.le.trans (td_le_one _ _)))
    exact hi.congr ((ae_restrict_mem hS).mono fun z hz => by
      simp only [Function.comp_apply,f,htd,hs z hz])
  · have ha : ∀ᵐ z ∂μ, 0 < td (rep (proj z)) 0 := by
      have hne : ∀ᵐ z ∂(volume : Measure E), z ≠ 0 := by simp [ae_iff]
      filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hne] with z hz hn
      rw [htd,hs z hz]
      exact norm_pos_iff.mpr hn
    rw [← hpres.map_eq]
    exact (ae_map_iff hpres.measurable.aemeasurable
      (measurableSet_lt measurable_const
        (continuous_td.comp (continuous_id.prodMk (continuous_const (y := (0:E))))).measurable)).mpr ha

lemma static_moment (ha : a ∈ Ioo (-3:ℝ) 0) (hj : 0 < j)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hdet : ∀ u, j ≤ jac Y u)
    (hε : ε ∈ Ioc (0:ℝ) 1) (p q : E) :
    (∫ u, radius ε Y p q u ^ a ∂dq) ≤ 2*j⁻¹ * (∫ z, td z 0 ^ a ∂dq) := by
  let g := fun z : E => min 1 (ε+td z 0) ^ a
  have hp : Periodic3 g := fun z w h => by simp only [g,td,h]
  have hgp (z : E) : 0 < min 1 (ε+td z 0) :=
    lt_min one_pos (add_pos_of_pos_of_nonneg hε.1 (td_nonneg _ _))
  have hg : Continuous g := (continuous_const.min (continuous_const.add
    (continuous_td.comp (continuous_id.prodMk (continuous_const (y := (0:E))))))).rpow_const
      (fun z => Or.inl (hgp z).ne')
  obtain ⟨hi,hae⟩ := negative_moment ha.1
  have hint : (∫ z, g z ∂dq) ≤ ∫ z, td z 0 ^ a ∂dq :=
    integral_mono_ae (integrable_dq_cont hg) hi (hae.mono fun z hz =>
      rpow_le_rpow_of_nonpos hz (le_min (td_le_one _ _) (le_add_of_nonneg_left hε.1.le)) ha.2.le)
  have hj' (u) := hj.trans_le (hdet u)
  have hb := hy.bijective hc hj'
  have hbound (p : E) : (∫ u, g (Y p-Y u) ∂dq) ≤ j⁻¹ * (∫ z, td z 0 ^ a ∂dq) := by
    have h₁ : Periodic3 (fun z => g (Y p-z)) :=
      fun z w h => hp _ _ (by rw [proj_sub,proj_sub,h])
    rw [integral_rho hy (hc.differentiable (by simp)) hb hj' h₁]
    have h₂ : Continuous (fun z => g (Y p-z)) := hg.comp (continuous_const (y := Y p) |>.sub continuous_id)
    refine (integral_mono (integrable_dq_cont ((rho_smooth hc hj' hb).continuous.smul h₂))
      ((integrable_dq_cont h₂).const_mul j⁻¹) (fun z =>
        mul_le_mul_of_nonneg_right (inv_anti₀ hj (hdet _)) (rpow_nonneg (hgp _).le _))).trans ?_
    rw [integral_const_mul,integral_sub_dq hp hg.measurable]
    exact mul_le_mul_of_nonneg_left hint (inv_pos.mpr hj).le
  have hit (p) : Integrable (fun z => g (Y p-Y z)) dq := integrable_dq_cont (hg.comp ((continuous_const (y := Y p)).sub hc.continuous))
  have hd (u) := hε.1.trans_le (radius_bounds hε Y p q u).1
  have hir := integrable_dq_cont ((radius_cont hc.continuous ε p q).rpow_const
    (fun u => Or.inl (hd u).ne') (p := a))
  have he (u) : radius ε Y p q u ^ a ≤ g (Y p-Y u) + g (Y q-Y u) := by
    have h (v : E) : g (Y v-Y u) = min 1 (ε+td (Y v) (Y u)) ^ a := by
      simp only [g,Limit.td_sub]
    have hn (z : E) : 0 ≤ g z := rpow_nonneg (hgp _).le _
    rcases le_total (td (Y p) (Y u)) (td (Y q) (Y u)) with h'|h'
    · refine le_trans ?_ (le_add_of_nonneg_right (hn _))
      rw [h,radius,min_eq_left (add_le_add_right h' ε)]
    · refine le_trans ?_ (le_add_of_nonneg_left (hn _))
      rw [h,radius,min_eq_right (add_le_add_right h' ε)]
  refine (integral_mono hir ((hit p).add (hit q)) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hit p) (hit q)]
  exact (add_le_add (hbound p) (hbound q)).trans_eq (by ring)

lemma trade_power (ha : a ∈ Ioo (0:ℝ) 1) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r^(a-3) ≤ τ^(a/6-1) + τ^(a/6)*r^(a/2-3) := by
  have he (b : ℝ) : (r ^ 3)^b = r^(3*b) := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  rcases le_total (r^3) τ with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (rpow_nonneg hτ.le _))
    have h' := rpow_le_rpow (pow_nonneg hr.le _) h (show 0 ≤ a/6 from div_nonneg ha.1.le (by norm_num))
    rw [he,show 3*(a/6) = a/2 by ring] at h'
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (rpow_nonneg hr.le _))
    rw [← rpow_add hr,show a/2+(a/2-3) = a-3 by ring]
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hτ.le _)
      (rpow_nonneg hr.le _)))
    have h' := rpow_le_rpow_of_nonpos hτ h (show a/6-1 ≤ 0 by linarith [ha.2])
    rw [he] at h'
    exact (rpow_le_rpow_of_exponent_ge hr hr' (by linarith [ha.1])).trans h'

lemma improved_moment (ha : a ∈ Ioo (0:ℝ) 1) (hc : 0 < c) :
    ∃ W : ℝ, 0 < W ∧ ∀ τ : ℝ, 0 < τ → ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y →
      (∀ u, c*τ ≤ jac Y u) → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ p q : E,
      (∫ u, radius ε Y p q u ^ (a-3) ∂dq) ≤ W * τ^(a/6-1) := by
  let I := ∫ z, td z 0 ^ (a/2-3) ∂dq
  have hi : 0 ≤ I := integral_nonneg fun z => rpow_nonneg (td_nonneg _ _) _
  refine ⟨1+2*c⁻¹*I,by positivity,?_⟩
  intro τ hτ Y hy hY hj ε hε p q
  let r := radius ε Y p q
  have h (u) := radius_bounds hε Y p q u
  have hr (u) : 0 < r u := hε.1.trans_le (h u).1
  have hint (b : ℝ) : Integrable (fun u => r u ^ b) dq :=
    integrable_dq_cont ((radius_cont hY.continuous ε p q).rpow_const
      (fun u => Or.inl (hr u).ne'))
  have h₁ := static_moment (a := a/2-3) ⟨by linarith [ha.1],by linarith [ha.2]⟩
    (mul_pos hc hτ) hy hY hj hε p q
  refine (integral_mono (hint _) ((integrable_const _).add ((hint _).const_mul _))
    (fun u => trade_power ha hτ (hr u) (h u).2)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((hint _).const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hτ.le _))).trans_eq ?_
  unfold I
  rw [rpow_sub_one hτ.ne',mul_inv_rev]
  ring

end ColdSheet.Three.BeforeTime
