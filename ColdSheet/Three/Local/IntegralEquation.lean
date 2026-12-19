/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Adapted from ../quintic/inputs/openai-math/lean/OAI/Geometry/WeakMTW/Analysis/IntegralEquation.lean.
OpenAI, Apache License 2.0 (see ../Soft/LICENSE.apache-2.0). The source has no file header.
Here the vector field is smooth only on an open subset of a Banach space.
-/
import ColdSheet.Three.Local.Postcomp
import ColdSheet.Three.Soft.IntegralEquation

noncomputable section
open Set Filter OAI.WeakMTWGlobalSupport.SmoothODE
open scoped Topology ContDiff unitInterval
namespace ColdSheet.Three.Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Inverse
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace E]

theorem inverse_on {f : E → F} {S : Set E} (hs : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    {a : E} (haS : a ∈ S) {e : E ≃L[ℝ] F} (he : HasFDerivAt f (e : E →L[ℝ] F) a) :
    ∃ (g : F → E) (V : Set F), IsOpen V ∧ f a ∈ V ∧
      g (f a) = a ∧ ContDiffOn ℝ ∞ g V ∧ ∀ y ∈ V, f (g y) = y ∧ g y ∈ S := by
  have hfa := (hf a haS).contDiffAt (hs.mem_nhds haS)
  let P := hfa.toOpenPartialHomeomorph f he (by simp)
  have hP : (P : E → F) = f := rfl
  have ha : a ∈ P.source := hfa.mem_toOpenPartialHomeomorph_source he (by simp)
  let U : Set E := S ∩ (fderiv ℝ f) ⁻¹' Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hU : IsOpen U := ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hf).2.continuousOn.isOpen_inter_preimage hs
      ContinuousLinearEquiv.isOpen
  have haU : a ∈ U := ⟨haS,e, he.fderiv.symm⟩
  let V := P.target ∩ P.symm ⁻¹' U
  have hV : IsOpen V := P.isOpen_inter_preimage_symm hU
  have hv : f a ∈ V := by
    refine ⟨P.map_source ha, ?_⟩
    change P.symm (f a) ∈ U
    rw [← hP, P.left_inv ha]
    exact haU
  refine ⟨P.symm, V, hV, hv, ?_, ?_, ?_⟩
  · exact P.left_inv ha
  · intro y hy
    obtain ⟨e', he'⟩ := hy.2.2
    apply ContDiffAt.contDiffWithinAt
    apply P.contDiffAt_symm hy.1 (f₀' := e')
    · rw [hP, he']
      exact ((hf _ hy.2.1).contDiffAt (hs.mem_nhds hy.2.1)).differentiableAt (by simp) |>.hasFDerivAt
    · rw [hP]
      exact (hf _ hy.2.1).contDiffAt (hs.mem_nhds hy.2.1)
  · intro y hy
    exact ⟨P.right_inv hy.1,hy.2.1⟩

end Inverse

variable [CompleteSpace E]

theorem local_curves {f : E → E} {S : Set E} (ho : IsOpen S)
    (hf : ContDiffOn ℝ ∞ f S) {x₀ : E} (hx : x₀ ∈ S) :
    ∃ (U : Set (ℝ × E)) (Ψ : ℝ × E → C(I, E)),
      IsOpen U ∧ (0, x₀) ∈ U ∧ ContDiffOn ℝ ∞ Ψ U ∧
      Ψ (0, x₀) = ContinuousMap.const I x₀ ∧
      ∀ q ∈ U, Ψ q ∈ mapsIn I S ∧ Ψ q = ContinuousMap.const I q.2 +
        q.1 • integralOperator (post f (Ψ q)) := by
  let B : C(I, E) → C(I, E) := fun u =>
    integralOperator (post f u)
  have hB : ContDiffOn ℝ ∞ B (mapsIn I S) :=
    integralOperator.contDiff.comp_contDiffOn (post_smooth ho hf)
  let H : ℝ × C(I, E) → ℝ × C(I, E) := fun z => (z.1, z.2 - z.1 • B z.2)
  let W : Set (ℝ × C(I,E)) := Prod.snd ⁻¹' mapsIn I S
  have hW : IsOpen W := (mapsIn_open ho).preimage continuous_snd
  have hH : ContDiffOn ℝ ∞ H W :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (contDiffOn_fst.smul
      (hB.comp contDiffOn_snd (fun _ h => h))))
  let u₀ : C(I, E) := ContinuousMap.const I x₀
  have hu₀ : u₀ ∈ mapsIn I S := fun _ => hx
  have hb := (hB _ hu₀).contDiffAt ((mapsIn_open ho).mem_nhds hu₀)
  have hHd : HasFDerivAt H (subtractShear (B u₀) : (ℝ × C(I, E)) →L[ℝ] (ℝ × C(I, E)))
      (0, u₀) := by
    have hdB : HasFDerivAt (fun z : ℝ × C(I, E) => B z.2)
        ((fderiv ℝ B u₀).comp (ContinuousLinearMap.snd ℝ ℝ C(I, E))) (0, u₀) :=
      HasFDerivAt.comp (f := Prod.snd) (g := B) (0, u₀)
        (hb.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
    have hd := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub
      (hasFDerivAt_fst.smul hdB))
    convert! hd using 1
    ext z <;> simp [subtractShear]
  obtain ⟨g, V, hVo, hVmem, hg0, hg, hgr⟩ := inverse_on hW hH (show (0,u₀) ∈ W from hu₀) hHd
  have hH0 : H (0, u₀) = (0, u₀) := by simp [H]
  rw [hH0] at hVmem hg0
  let J : ℝ × E → ℝ × C(I, E) := fun q => (q.1, ContinuousMap.const I q.2)
  have hJ : ContDiff ℝ ∞ J :=
    contDiff_fst.prodMk ((ContinuousLinearMap.const ℝ I : E →L[ℝ] C(I, E)).contDiff.comp contDiff_snd)
  refine ⟨J ⁻¹' V, fun q => (g (J q)).2, hVo.preimage hJ.continuous, hVmem, ?_, ?_, ?_⟩
  · exact (hg.comp hJ.contDiffOn (fun q hq => hq)).snd
  · exact congrArg Prod.snd hg0
  · intro q hq
    obtain ⟨he,heW⟩ := hgr (J q) hq
    refine ⟨heW,?_⟩
    have he1 : (g (J q)).1 = q.1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change (g (J q)).2 - (g (J q)).1 • B (g (J q)).2 = ContinuousMap.const I q.2 at he2
    rw [he1] at he2
    exact sub_eq_iff_eq_add.mp he2

end ColdSheet.Three.Local
