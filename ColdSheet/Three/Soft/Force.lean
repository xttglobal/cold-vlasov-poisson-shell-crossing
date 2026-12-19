/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Soft.CurveComposition
import ColdSheet.Three.Torus

/-! The source positions live on the compact cube. One extra observer
travels in the same force field and contributes no mass to it. -/
noncomputable section
open MeasureTheory Set Filter OAI.WeakMTWGlobalSupport
open scoped Topology ContDiff NNReal
namespace ColdSheet.Three.Soft

abbrev Box := ↥cube
scoped instance : CompactSpace Box := isCompact_iff_compactSpace.mp isCompact_cube
abbrev Source := C(Box,E)
abbrev State := Source × E

def representative (q : Torus) : Box := ⟨rep q, rep_mem q⟩

theorem representative_measurable : Measurable representative :=
  measurable_rep.subtype_mk

theorem source_integrable (x : Source) :
    Integrable (fun q => x (representative q)) torusVolume :=
  Integrable.of_bound (x.continuous.measurable.comp representative_measurable).aestronglyMeasurable
    ‖x‖ (Eventually.of_forall fun q => x.norm_coe_le_norm (representative q))

theorem norm_avg_le {f : Torus → E} {B : ℝ} (h : ∀ q, ‖f q‖ ≤ B) :
    ‖∫ q, f q ∂torusVolume‖ ≤ B := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := torusVolume) (f := f) (Eventually.of_forall h)

def average : Source →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ q, x (representative q) ∂torusVolume
      map_add' := fun x y => integral_add (source_integrable x) (source_integrable y)
      map_smul' := fun a x => integral_smul a _ }
    1 (fun x => by rw [one_mul]; exact norm_avg_le fun q => x.norm_coe_le_norm (representative q))

def rows : C(Box × Box,E) →L[ℝ] C(Box,Source) where
  toFun := ContinuousMap.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_curry

def averagedRows : C(Box × Box,E) →L[ℝ] Source :=
  (average.compLeftContinuous ℝ Box).comp rows

def diffs : Source →L[ℝ] C(Box × Box,E) :=
  ContinuousMap.compCLM ℝ E ⟨Prod.fst,continuous_fst⟩ -
    ContinuousMap.compCLM ℝ E ⟨Prod.snd,continuous_snd⟩

def off : State →L[ℝ] Source :=
  (ContinuousLinearMap.const ℝ Box).comp (ContinuousLinearMap.snd ℝ Source E) -
    ContinuousLinearMap.fst ℝ Source E

def force (k : C(E,E)) (x : Source) : Source :=
  averagedRows (k.comp (diffs x))

def observe (k : C(E,E)) (z : State) : E :=
  average (k.comp (off z))

def accel (k : C(E,E)) (z : State) : State := (force k z.1, observe k z)

theorem observe_apply (k : C(E,E)) (z : State) :
    observe k z = ∫ q, k (z.2 - z.1 (representative q)) ∂torusVolume := rfl

theorem force_apply (k : C(E,E)) (x : Source) (p : Box) :
    force k x p = observe k (x, x p) := rfl

theorem force_smooth {k : C(E,E)} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (force k) := by
  have hd : ContDiff ℝ ∞ (fun x => k.comp (diffs x)) :=
    (SmoothCurveComposition.contDiff_postcomp hk).comp diffs.contDiff
  exact averagedRows.contDiff.comp hd

theorem observe_smooth {k : C(E,E)} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (observe k) :=
  average.contDiff.comp ((SmoothCurveComposition.contDiff_postcomp hk).comp off.contDiff)

theorem accel_smooth {k : C(E,E)} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (accel k) :=
  ((force_smooth hk).comp contDiff_fst).prodMk (observe_smooth hk)

theorem accel_bound {k : C(E,E)} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖k x‖ ≤ B) (z : State) :
    ‖accel k z‖ ≤ B := by
  have h (w : State) : ‖observe k w‖ ≤ B := norm_avg_le fun q => hb _
  rw [accel, Prod.norm_def]
  exact max_le ((ContinuousMap.norm_le _ hB).mpr fun p => h (z.1, z.1 p)) (h z)

theorem observe_lip {k : C(E,E)} {L : ℝ≥0} (hl : LipschitzWith L k) (z w : State)
    {d : ℝ} (h₁ : ∀ p, ‖z.1 p - w.1 p‖ ≤ d) (h₂ : ‖z.2-w.2‖ ≤ d) :
    ‖observe k z - observe k w‖ ≤ 2*(L:ℝ)*d := by
  rw [observe_apply, observe_apply, ← integral_sub (f := fun q => k (z.2 - z.1 (representative q)))
    (g := fun q => k (w.2 - w.1 (representative q))) (source_integrable (k.comp (off z)))
    (source_integrable (k.comp (off w)))]
  apply norm_avg_le
  intro q
  refine (hl.norm_sub_le _ _).trans ?_
  rw [sub_sub_sub_comm, mul_comm (2:ℝ), mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₂ (h₁ _))) L.coe_nonneg

theorem accel_lip {k : C(E,E)} {L : ℝ≥0} (hl : LipschitzWith L k) (z w : State) :
    ‖accel k z - accel k w‖ ≤ 2*(L:ℝ)*‖z-w‖ := by
  have h₁ (p : Box) : ‖z.1 p - w.1 p‖ ≤ ‖z-w‖ :=
    ((z.1-w.1).norm_coe_le_norm p).trans (le_max_left _ _)
  have h₂ : ‖z.2-w.2‖ ≤ ‖z-w‖ := le_max_right _ _
  rw [Prod.norm_def]
  refine max_le ((ContinuousMap.norm_le _ (by positivity)).mpr fun p => ?_)
    (observe_lip hl z w h₁ h₂)
  exact observe_lip hl (z.1,z.1 p) (w.1,w.1 p) h₁ (h₁ p)

end ColdSheet.Three.Soft
