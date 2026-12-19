/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
The uniqueness argument and differentiation of integral curves are adapted from
../quintic/inputs/openai-math/lean/OAI/Geometry/WeakMTW/Analysis/SmoothFlow.lean and
../quintic/inputs/openai-math/lean/OAI/Geometry/WeakMTW/Analysis/IntegralEquation.lean.
OpenAI, Apache License 2.0 (see ../Soft/LICENSE.apache-2.0). Neither source has a file header.
The field need only be smooth on the open set traversed by the curves.
-/
import ColdSheet.Three.Local.IntegralEquation
import ColdSheet.Three.Soft.Propagate

noncomputable section
open Set Filter OAI.WeakMTWGlobalSupport.SmoothODE ColdSheet.Three.Soft
open scoped Topology ContDiff unitInterval
namespace ColdSheet.Three.Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {S : Set H} {f : H → H}

theorem unique_on (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    {u v : ℝ → H} (hu : Solves f 1 u) (hv : Solves f 1 v)
    (hs : MapsTo u (Icc 0 1) S) (ht : MapsTo v (Icc 0 1) S) (h0 : u 0 = v 0) :
    EqOn u v (Icc 0 1) := by
  let R := u '' Icc 0 1 ∪ v '' Icc 0 1
  have hR : IsCompact R := (isCompact_Icc.image_of_continuousOn hu.cont).union
    (isCompact_Icc.image_of_continuousOn hv.cont)
  have hsub : R ⊆ S := union_subset hs.image_subset ht.image_subset
  have hl : LocallyLipschitzOn R f := by
    intro x hx
    have hc : ContDiffAt ℝ 1 f x :=
      ((hf x (hsub hx)).contDiffAt (ho.mem_nhds (hsub hx))).of_le (by simp)
    obtain ⟨K,t,h,hk⟩ := hc.exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds h,hk⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hR
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hK) hu.cont
    (fun t ht => (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht))) hv.cont
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) h0

variable [CompleteSpace H]

theorem path_solves {v : C(I,H)} (hf : ContinuousOn f S) (hs : v ∈ mapsIn I S)
    {x : H} {c : ℝ} (he : v = ContinuousMap.const I x + c • integralOperator (post f v)) :
    Solves (fun z => c • f z) 1 (fun s => v (projIcc 0 1 zero_le_one s)) := by
  let w := fun s : ℝ => post f v (projIcc 0 1 zero_le_one s)
  have hw : Continuous w := (post f v).continuous.comp continuous_projIcc
  intro t ht
  have hd := ((intervalIntegral.integral_hasDerivAt_right
    (hw.intervalIntegrable 0 t) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).const_smul c).const_add x
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, v (projIcc 0 1 zero_le_one s) =
      x + c • ∫ r in (0 : ℝ)..s, w r := by
    intro s hs'
    have h := congrArg (fun z : C(I,H) => z ⟨s, hs'⟩) he
    simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
      integralOperator_apply, projIcc_of_mem zero_le_one hs'] using h
  have hd' := hd.hasDerivWithinAt.congr_of_mem heq ht
  simpa only [w,post_apply hf hs] using hd'

theorem endpoint_on (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) {z : H} (hz : z ∈ S) :
    ∃ (U : Set (ℝ × H)) (F : ℝ × H → H), IsOpen U ∧ (0,z) ∈ U ∧
      ContDiffOn ℝ ∞ F U ∧ ∀ {T : ℝ} {u : ℝ → H}, Solves f T u → MapsTo u (Icc 0 T) S →
      ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → (b-a,u a) ∈ U → F (b-a,u a) = u b := by
  obtain ⟨U,Ψ,hU,hz,hΨ,_,he⟩ := local_curves ho hf hz
  refine ⟨U,fun q => Ψ q 1,hU,hz,contDiffOn_endpoint hΨ,?_⟩
  intro T u hu hS a b ha hb h
  obtain ⟨hs,hv⟩ := he (b-a,u a) h
  have hd := path_solves hf.continuousOn hs hv
  have h₀ : Ψ (b-a,u a) (projIcc 0 1 zero_le_one 0) = u (a + (b-a)*0) := by
    simpa using congrArg (fun w : C(I,H) => w 0) hv
  have hscale : MapsTo (fun t => u (a + (b-a)*t)) (Icc (0:ℝ) 1) S := by
    intro t ht
    apply hS
    change a + (b-a)*t ∈ Icc 0 T
    rw [show a + (b-a)*t = (1-t) • a + t • b by simp only [smul_eq_mul]; ring]
    exact convex_Icc _ _ ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hfg : ContDiffOn ℝ ∞ (fun w => (b-a) • f w) S := hf.const_smul _
  have h1 := unique_on ho hfg hd (hu.rescale ha hb) (fun _ _ => hs _) hscale h₀
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa using h1

end ColdSheet.Three.Local
