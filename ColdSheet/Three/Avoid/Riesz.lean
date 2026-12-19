/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Compactification.StoneCech

/-! A positive linear form on path tests dominated by a cone of costs. -/
noncomputable section
open MeasureTheory Set Filter CompactlySupported
open scoped Topology ENNReal
namespace ColdSheet.Three.Weak.SP

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

theorem compact_riesz (l : C(S,ℝ) →ₗ[ℝ] ℝ) (hl : ∀ g, 0 ≤ g → 0 ≤ l g)
    (hl1 : l 1 = 1) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ ∀ g : C(S,ℝ), (∫ x, g x ∂μ) = l g := by
  let L : C_c(S,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => l f.toContinuousMap
      map_add' := fun x y => l.map_add x.toContinuousMap y.toContinuousMap
      map_smul' := fun c x => l.map_smul c x.toContinuousMap
      monotone' := by
        intro x y h
        have hn : 0 ≤ l (y.toContinuousMap - x.toContinuousMap) :=
          hl _ (fun z => sub_nonneg.mpr (h z))
        rwa [map_sub,sub_nonneg] at hn }
  let μ := RealRMK.rieszMeasure L
  have hi (g : C(S,ℝ)) : (∫ x, g x ∂μ) = l g :=
    RealRMK.integral_rieszMeasure L ⟨g, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,⟨?_⟩,hi⟩
  have hone : (∫ _ : S, (1:ℝ) ∂μ) = 1 := (hi 1).trans hl1
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def] at hone
  simpa only [ENNReal.ofReal_toReal (measure_ne_top μ univ), ENNReal.ofReal_one] using
    congrArg ENNReal.ofReal hone

theorem cone_probability [Nonempty S] (P : PointedCone ℝ C(S,ℝ))
    (hnn : ∀ g, 0 ≤ g → g ∈ P)
    (hc : ∀ a : ℝ, a • (1 : C(S,ℝ)) ∈ P → 0 ≤ a) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ ∀ g ∈ P, 0 ≤ ∫ x, g x ∂μ := by
  let p := Classical.arbitrary S
  let eval : C(S,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => g p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let V := Submodule.span ℝ ({1} : Set C(S,ℝ))
  have hor (g : (eval.toPMap V).domain) (hg : (g : C(S,ℝ)) ∈ P) :
      0 ≤ eval.toPMap V g := by
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (show g.val ∈ V from g.property)
    change 0 ≤ (g : C(S,ℝ)) p
    rw [← ha]
    simpa using hc a (ha.symm ▸ hg)
  have hd (g : C(S,ℝ)) : ∃ x : (eval.toPMap V).domain, (x : C(S,ℝ)) + g ∈ P := by
    refine ⟨⟨‖g‖ • 1,Submodule.mem_span_singleton.mpr ⟨‖g‖,rfl⟩⟩,hnn _ ?_⟩
    intro x
    have hx := neg_le_abs (g x) |>.trans ((Real.norm_eq_abs (g x)).ge.trans (g.norm_coe_le_norm x))
    change 0 ≤ ‖g‖ * 1 + g x
    rw [mul_one]
    linarith only [hx]
  obtain ⟨l,hl,hpos⟩ := riesz_extension P (eval.toPMap V) hor hd
  have hl1 : l 1 = 1 := hl ⟨1,Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩⟩
  obtain ⟨μ,hμ,hi⟩ := compact_riesz l (fun g hg => hpos _ (hnn g hg)) hl1
  exact ⟨μ,hμ,fun g hg => (hpos g hg).trans_eq (hi g).symm⟩

end ColdSheet.Three.Weak.SP
