/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The lemma unique_Icc is adapted from ../quintic/inputs/openai-math/lean/OAI/Geometry/WeakMTW/Analysis/SmoothFlow.lean.
OpenAI, Apache License 2.0 (see LICENSE.apache-2.0). The source has no file header.
Imports narrowed. The additional lemmas work on arbitrary compact time intervals.
-/
import ColdSheet.Three.Soft.IntegralEquation
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Clopen

/-! Joint smoothness of a family of trajectories. The field is autonomous.
A local endpoint map at zero duration works in either time direction. -/
noncomputable section
open Set Filter OAI.WeakMTWGlobalSupport
open scoped Topology ContDiff unitInterval
namespace ColdSheet.Three.Soft

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem unique_Icc {f : H → H} (hf : ContDiff ℝ 1 f) {u v : ℝ → H} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hdu : ∀ t ∈ Icc a b, HasDerivWithinAt u (f (u t)) (Icc a b) t)
    (hdv : ∀ t ∈ Icc a b, HasDerivWithinAt v (f (v t)) (Icc a b) t)
    (h0 : u a = v a) : EqOn u v (Icc a b) := by
  let S := u '' Icc a b ∪ v '' Icc a b
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hu).union
    (isCompact_Icc.image_of_continuousOn hv)
  obtain ⟨K, hK⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hK) hu
    (fun t ht => (hdu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hv
    (fun t ht => (hdv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) h0

variable {f : H → H} {T : ℝ}

def Solves (f : H → H) (T : ℝ) (u : ℝ → H) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt u (f (u t)) (Icc 0 T) t

theorem Solves.cont {u : ℝ → H} (hu : Solves f T u) : ContinuousOn u (Icc 0 T) :=
  fun t ht => (hu t ht).continuousWithinAt

theorem Solves.unique {u v : ℝ → H} (hu : Solves f T u) (hv : Solves f T v)
    (hf : ContDiff ℝ ∞ f) (h : u 0 = v 0) : EqOn u v (Icc 0 T) :=
  unique_Icc (hf.of_le (by simp)) hu.cont hv.cont hu hv h

theorem Solves.rescale {u : ℝ → H} (hu : Solves f T u)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    Solves (fun z => (b-a) • f z) 1 (fun t => u (a + (b-a)*t)) := by
  have hs : MapsTo (fun t => a + (b-a)*t) (Icc (0:ℝ) 1) (Icc 0 T) := by
    intro t ht
    have he : a + (b-a)*t = (1-t) • a + t • b := by simp only [smul_eq_mul]; ring
    change a + (b-a)*t ∈ Icc 0 T
    rw [he]
    exact convex_Icc _ _ ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  intro t ht
  have hd := (hu _ (hs ht)).scomp t
    (((hasDerivAt_id' t).const_mul (b-a)).const_add a).hasDerivWithinAt hs
  simpa only [mul_one,Function.comp_def] using hd

variable [CompleteSpace H]

theorem local_endpoint (hf : ContDiff ℝ ∞ f) (z : H) :
    ∃ (U : Set (ℝ × H)) (F : ℝ × H → H), IsOpen U ∧ (0,z) ∈ U ∧
      ContDiffOn ℝ ∞ F U ∧ ∀ {T : ℝ} {u : ℝ → H}, Solves f T u →
      ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → (b-a,u a) ∈ U → F (b-a,u a) = u b := by
  obtain ⟨U,Ψ,hU,hz,hΨ,_,he⟩ := SmoothODE.exists_smooth_integral_curves hf z
  refine ⟨U,fun q => Ψ q 1,hU,hz,SmoothODE.contDiffOn_endpoint hΨ,?_⟩
  intro T u hu a b ha hb h
  let v : ℝ → H := fun r => Ψ (b-a,u a) (projIcc 0 1 zero_le_one r)
  have hv : Solves (fun w => (b-a) • f w) 1 v := by
    intro t ht
    simpa only [v, projIcc_of_mem zero_le_one ht, ContinuousMap.coe_mk] using
      SmoothODE.integral_curve_derivative (he _ h) ht
  have hv₀ : v 0 = u (a + (b-a)*0) := by
    simpa [v] using SmoothODE.integral_curve_initial (he _ h)
  have hfg : ContDiff ℝ ∞ (fun w => (b-a) • f w) := hf.const_smul _
  have h1 := hv.unique (hu.rescale ha hb) hfg hv₀
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa [v, add_sub_cancel] using h1

end ColdSheet.Three.Soft
