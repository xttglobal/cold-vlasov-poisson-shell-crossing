/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Force
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # The weak identity along one trajectory

Fubini will be used only after the one-dimensional fundamental theorem.
In particular there is no common null set assumption on the accelerations. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology NNReal ContDiff
namespace ColdSheet.Three
variable {X : Sheet} {I : Set ℝ} {T : ℝ} {K : Field} {ψ : Test}

theorem velocity_lip_time (h : LipVelocity X I) :
    ∃ C : ℝ≥0, ∀ q, LipschitzOnWith C (fun s => X.v s q) I := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨⟨C,hC⟩, fun q => LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [dist_eq_norm, Real.dist_eq]
  change _ ≤ C * |s - t|
  simpa only [td_self, add_zero] using h s hs t ht q q

theorem ae_interior (a b : ℝ) : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem TestOn.derivative_periodic (h : TestOn ψ T) (t : ℝ) (v : E) :
    Periodic3 (fun x => fderiv ℝ ψ (t,x,v)) := by
  intro x y hxy
  have he : (fun z => ψ (z + (t,x,v))) = (fun z => ψ (z + (t,y,v))) := by
    funext z
    exact h.2.1 (z.1+t) (z.2.2+v) (z.2.1+x) (z.2.1+y) (by rw [proj_add,proj_add,hxy])
  have h' := congrArg (fun f => fderiv ℝ f 0) he
  simpa only [fderiv_comp_add_right, zero_add] using h'

abbrev Tangent := ℝ × E × E
def orbit (X : Sheet) (q : E) (t : ℝ) : Tangent := (t,X.x t q,X.v t q)
def driftTime (_ : ℝ) (_ : Phase) : Tangent := (1,0,0)
def driftSpace (_ : ℝ) (z : Phase) : Tangent := (0,z.2,0)
def driftVelocity (K : Field) (X : Sheet) (t : ℝ) (z : Phase) : Tangent :=
  (0,0,fieldAt K (law X t) z.1)
def transport (K : Field) (X : Sheet) (ψ : Test) (t : ℝ) (z : Phase) : ℝ :=
  term ψ driftTime t z + term ψ driftSpace t z + term ψ (driftVelocity K X) t z

theorem orbit_lip (hr : Regularity X (Icc 0 T)) (q : E) :
    ∃ L, LipschitzOnWith L (orbit X q) (Icc 0 T) := by
  obtain ⟨_,hx⟩ := position_lip_time hr
  obtain ⟨_,hv⟩ := velocity_lip_time hr.2.2.2
  exact ⟨_, LipschitzWith.id.lipschitzOnWith.prodMk ((hx q).prodMk (hv q))⟩

theorem orbit_test_ac (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T) (hψ : TestOn ψ T) (q : E) :
    AbsolutelyContinuousOnInterval (ψ ∘ orbit X q) 0 T := by
  obtain ⟨L,hL⟩ := orbit_lip hr q
  have hc := isCompact_Icc.image_of_continuousOn hL.continuousOn
  have hloc := (hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hloc.locallyLipschitzOn
  have h := hM.comp hL (mapsTo_image _ _)
  rw [← uIcc_of_le hT] at h
  exact h.absolutelyContinuousOnInterval

theorem orbit_derivative (hp : Periodic3 K) (hm : Measurable K)
    (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T)) (hψ : TestOn ψ T) (q : E) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv (ψ ∘ orbit X q) t =
      transport K X ψ t (phaseMap X t q) := by
  filter_upwards [he q, ae_interior 0 T] with t hq ht
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have dh : HasDerivAt (orbit X q) (1,X.v t q,F K (X.x t) q) t :=
    (hasDerivAt_id' t).prodMk
      ((((hr.1 t ht').2.2 q).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).prodMk hq.2)
  have hχ := (hψ.1.differentiable (by simp) (orbit X q t)).hasFDerivAt
  rw [(hχ.comp_hasDerivAt t dh).deriv]
  have hD : fderiv ℝ ψ (t, rep (proj (X.x t q)), X.v t q) = fderiv ℝ ψ (orbit X q t) :=
    hψ.derivative_periodic t (X.v t q) _ _ (proj_rep _)
  simp only [transport, term, phaseMap, driftTime, driftSpace, driftVelocity, hD,
    fieldAt_law hp hm hr ht', ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem orbit_integral_zero (hp : Periodic3 K) (hm : Measurable K)
    (hr : Regularity X (Icc 0 T)) (he : SheetEq K X (Icc 0 T)) (hT : 0 ≤ T)
    (hψ : TestOn ψ T) (q : E) :
    (∫ t in Icc 0 T, transport K X ψ t (phaseMap X t q)) = 0 := by
  have h := (orbit_test_ac hr hT hψ q).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT, restrict_Ioc_eq_restrict_Icc] at h
  rw [← integral_congr_ae (orbit_derivative hp hm hr he hψ q), h]
  obtain ⟨a,b,_,ha,hb,_,hs⟩ := hψ.2.2
  have h0 : ψ (orbit X q 0) = 0 :=
    Classical.byContradiction fun h0 => ha.not_ge (hs 0 _ _ h0).1.1
  have h1 : ψ (orbit X q T) = 0 :=
    Classical.byContradiction fun h1 => hb.not_ge (hs T _ _ h1).1.2
  exact sub_eq_zero.mpr (h1.trans h0.symm)

end ColdSheet.Three
