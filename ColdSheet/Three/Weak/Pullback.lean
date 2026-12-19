/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Euclidean
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Pulling an ambient test back to the periodic cover

Only one directional derivative is needed. Compute it along a straight line
on the cover and its embedded curve, without constructing the whole Jacobian. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff
namespace ColdSheet.Three.Weak

def pullback (ψ : ATTest) : Test :=
  fun z => ψ (z.1, embed (proj z.2.1), z.2.2)

variable {T : ℝ} {ψ : ATTest} {g : Curve} {K : Field}

theorem pullback_test (hψ : ATTestOn ψ T) : TestOn (pullback ψ) T := by
  obtain ⟨hc, a,b,R,ha,hb,hR,hs⟩ := hψ
  refine ⟨hc.comp (contDiff_fst.prodMk
    ((smooth_angles.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))), ?_, a,b,R,ha,hb,hR,?_⟩
  · intro t v p q hpq
    simp only [pullback, hpq]
  · intro t x v h
    obtain ⟨ht,hr⟩ := hs t (embed (proj x),v) h
    exact ⟨ht, (norm_snd_le _).trans hr⟩

private theorem line_deriv (q v : E) :
    HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q

theorem pullback_derivative (hψ : ATTestOn ψ T) (t : ℝ) (q v w : E) :
    fderiv ℝ (pullback ψ) (t,q,v) (1,v,w) =
      fderiv ℝ ψ (t,embed (proj q),v) (1,spin (embed (proj q)) v,w) := by
  have ht := (hasDerivAt_id' (0:ℝ)).const_add t
  have hu := ht.prodMk ((line_deriv q v).prodMk (line_deriv v w))
  have he := ht.prodMk ((hasDerivAt_embed (line_deriv q v)).prodMk (line_deriv v w))
  have hl := (((pullback_test hψ).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hu)
  have hr := ((hψ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 he)
  simpa only [zero_smul, add_zero] using hl.unique hr

theorem weak_integrand (hψ : ATTestOn ψ T) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    fderiv ℝ ψ (t,encode z) (1,drift K g T t (encode z)) =
      term (pullback ψ) (fun _ _ => (1,0,0)) t z +
      term (pullback ψ) (fun _ p => (0,p.2,0)) t z +
      term (pullback ψ) (fun s p => (0,0,fieldAt K (g s) p.1)) t z := by
  rw [drift_encode ht, encode, term, term, term, ← map_add, ← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  simpa only [proj_rep] using
    (pullback_derivative hψ t (rep z.1) z.2 (fieldAt K (g t) z.1)).symm

theorem measurable_test (b : Drift) (hb : Measurable (uncurry b)) (ψ : ATTest) (t : ℝ) :
    Measurable (fun z => fderiv ℝ ψ (t,z) (1,b t z)) := by
  have hd := (measurable_fderiv ℝ ψ).comp
    (measurable_const (a := t) |>.prodMk (measurable_id (α := Ambient)))
  have hd' : Measurable (fun z => ((1:ℝ), b t z)) :=
    measurable_const.prodMk (hb.of_uncurry_left (x := t))
  exact isBoundedBilinearMap_apply.continuous.measurable.comp (hd.prodMk hd')

theorem ambient_equation (hw : WeakSolution K g T)
    (hb : Measurable (uncurry (drift K g T))) (ψ : ATTest) (hψ : ATTestOn ψ T) :
    (∫ t in Icc 0 T, ∫ z, fderiv ℝ ψ (t,z) (1,drift K g T t z) ∂ambientLaw g t) = 0 := by
  have h := (hw.2.2.2.2 _ (pullback_test hψ)).2.2.2
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) h
  intro t ht
  dsimp only
  rw [ambientLaw, integral_map continuous_encode.measurable.aemeasurable
    (measurable_test _ hb ψ t).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (weak_integrand hψ ht))

theorem ambient_narrow (hw : WeakSolution K g T) (f : Ambient → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ContinuousOn (fun t => ∫ z, f z ∂ambientLaw g t) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := (hfc.isCompact_range hf).exists_bound_of_continuousOn continuousOn_id
  have hb : ∀ z, |(f ∘ encode) z| ≤ C := fun z =>
    (Real.norm_eq_abs _).symm.le.trans (hC _ (mem_range_self (encode z)))
  exact (hw.2.1 _ (hf.comp continuous_encode) ⟨C,hb⟩).congr fun t _ =>
    integral_map continuous_encode.measurable.aemeasurable hf.aestronglyMeasurable

end ColdSheet.Three.Weak
