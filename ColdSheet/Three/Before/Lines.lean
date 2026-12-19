/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Potential
import ColdSheet.Three.Density.Translate
import ColdSheet.Three.Force
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration by parts through a singular point

Almost every coordinate circle misses the pole. The derivative of a product
with Γ is integrable, so integrate on those circles and use Fubini. This
requires no estimate on the size of Γ at the pole. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three

private lemma proj_axis (i : Fin 3) : proj (axes i) = 0 := by
  funext j
  change (axes i j : UnitAddCircle) = 0
  rw [axes, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  split
  · exact AddCircle.coe_period 1
  · exact AddCircle.coe_zero 1

private lemma ae_line (i : Fin 3) :
    ∀ᵐ q ∂dq, ∀ t : ℝ, proj (q + t • axes i) ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have hπ : MeasurePreserving proj dq (volume : Measure Torus) :=
    ⟨continuous_proj.measurable, map_proj_dq⟩
  have he : MeasurePreserving (fun x => proj x j) dq (volume : Measure UnitAddCircle) :=
    (measurePreserving_eval (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) j).comp hπ
  have hz : ∀ᵐ q ∂dq, proj q j ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact (he.measure_preimage (measurableSet_singleton 0).nullMeasurableSet).trans
      (by rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp)
  filter_upwards [hz] with q hq
  intro t ht
  apply hq
  have h := congrFun ht j
  have h0 : axes i j = 0 := by simp [axes,EuclideanSpace.basisFun_apply,hj]
  change ((q j + t * axes i j : ℝ) : UnitAddCircle) = 0 at h
  rw [h0,mul_zero,add_zero] at h
  exact h

/-- A derivative which is integrable on the torus has mean zero when its
primitive is periodic and differentiable along lines avoiding the pole. -/
lemma singular_derivative_zero {P D : Potential} (i : Fin 3)
    (hp : Periodic3 P) (hd : Periodic3 D) (hm : Measurable D) (hi : Integrable D dq)
    (hder : ∀ (q : E) (t : ℝ), proj (q + t • axes i) ≠ 0 →
      HasDerivAt (fun s : ℝ => P (q + s • axes i)) (D (q + t • axes i)) t) :
    (∫ q, D q ∂dq) = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let f : ℝ → E → ℝ := fun t q => D (q + t • axes i)
  have hmeas : Measurable (Function.uncurry f) :=
    hm.comp (measurable_snd.add (measurable_fst.smul measurable_const))
  have hnorm (t : ℝ) : (∫ q, ‖f t q‖ ∂dq) = ∫ q, ‖D q‖ ∂dq :=
    integral_add_dq_measurable (fun x y h => congrArg norm (hd x y h)) hm.norm (t • axes i)
  have hf : Integrable (Function.uncurry f) (μ.prod dq) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨Eventually.of_forall
      (fun t => integrable_add_dq hd hm hi (t • axes i)),?_⟩
    haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
    exact (integrable_const (∫ q, ‖D q‖ ∂dq)).congr (Eventually.of_forall fun t => (hnorm t).symm)
  have he (t : ℝ) : (∫ q, f t q ∂dq) = ∫ q, D q ∂dq :=
    integral_add_dq_measurable hd hm (t • axes i)
  have hs : (fun q => ∫ t, f t q ∂μ) =ᵐ[dq] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_line i, hf.prod_left_ae] with q hq hq'
    have hint : IntervalIntegrable (fun t => f t q) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hq'
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hder q t (hq t)) hint
    rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,add_zero,
      hp _ q (by rw [proj_add,proj_axis,add_zero]),sub_self] at h
    exact h
  have h := integral_integral_swap hf
  rw [integral_congr_ae hs,integral_zero,funext he] at h
  simpa [μ] using h

variable {Γ : Potential} {K : Field}

lemma IsGreen.measurable_gamma (hg : IsGreen Γ K) : Measurable Γ := by
  let s : Set E := {z | proj z = 0}
  refine measurable_of_restrict_of_restrict_compl
    (show MeasurableSet s from (isClosed_eq continuous_proj continuous_const).measurableSet) ?_ ?_
  · have he : s.restrict Γ = (fun _ => Γ 0) := funext fun z =>
      hg.1 _ 0 (z.property.trans proj_zero.symm)
    rw [he]
    exact measurable_const
  · exact (continuousOn_iff_continuous_restrict.mp
      (continuousOn_of_forall_continuousAt (fun z hz =>
        (hg.2.2.2.2.2.2.1 z hz).1.continuousAt))).measurable

/-- The distributional first derivative follows from the stated off-pole
gradient and the two L¹ bounds, with no additional Green hypothesis. -/
theorem IsGreen.ibp (hg : IsGreen Γ K) {ψ : Potential} (hp : Periodic3 ψ)
    (hc : ContDiff ℝ ∞ ψ) (i : Fin 3) :
    (∫ z, K z i * ψ z ∂dq) = ∫ z, Γ z * fderiv ℝ ψ z (axes i) ∂dq := by
  let d : Potential := fun z => fderiv ℝ ψ z (axes i)
  have hdp : Periodic3 d := fun x y h => congrArg (fun l : E →L[ℝ] ℝ => l (axes i))
    (hp.derivative x y h)
  have hdc : Continuous d := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨a,ha⟩ := hdp.bounded hdc
  obtain ⟨b,hb⟩ := hp.bounded hc.continuous
  let p : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have h1 : Integrable (fun z => Γ z * d z) dq :=
    hg.2.2.1.mul_bdd hdc.aestronglyMeasurable (Eventually.of_forall ha)
  have h2 : Integrable (fun z => K z i * ψ z) dq :=
    (p.integrable_comp hg.2.2.2.1).mul_bdd hc.continuous.aestronglyMeasurable
      (Eventually.of_forall hb)
  have hm : Measurable (fun z => Γ z * d z - K z i * ψ z) :=
    (hg.measurable_gamma.mul hdc.measurable).sub
      ((p.continuous.measurable.comp hg.measurable).mul hc.continuous.measurable)
  have h := singular_derivative_zero (P := fun z => Γ z * ψ z) i
    (fun x y h => by dsimp only; rw [hg.1 x y h,hp x y h])
    (fun x y h => by dsimp only; rw [hg.1 x y h,hdp x y h,hg.2.1 x y h,hp x y h]) hm (h1.sub h2) (by
      intro q t hz
      have hv : HasDerivAt (fun s : ℝ => q + s • axes i) (axes i) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (axes i)).const_add q
      obtain ⟨hΓ,hK⟩ := hg.2.2.2.2.2.2.1 _ hz
      have hΓ' := (hΓ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hv rfl
      have hψ' := ((hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hv)
      refine (hΓ'.mul hψ').congr_deriv ?_
      change fderiv ℝ Γ _ (axes i) * ψ _ + Γ _ * d _ = Γ _ * d _ - K _ i * ψ _
      rw [hK,PiLp.neg_apply,← inner_gradient_left,EuclideanSpace.inner_basisFun_real,
        neg_mul,sub_neg_eq_add,add_comm])
  rw [integral_sub h1 h2] at h
  exact (sub_eq_zero.mp h).symm

end ColdSheet.Three
