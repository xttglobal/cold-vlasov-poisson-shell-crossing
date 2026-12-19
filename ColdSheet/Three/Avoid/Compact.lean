/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.ProperSpace

/-! An approximate modulus of continuity suffices at each positive scale. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Weak.SP

variable {D V : Type*} [MetricSpace D] [CompactSpace D] [MetricSpace V] [ProperSpace V]

theorem trial_cauchy (U : Ultrafilter C(D,V))
    (hb : ∃ K : Set V, IsCompact K ∧ ∀ᶠ γ in (U : Filter C(D,V)), ∀ t, γ t ∈ K)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ γ in (U : Filter C(D,V)), ∀ s t, dist s t < δ → dist (γ s) (γ t) < ε) :
    Cauchy (U : Filter C(D,V)) := by
  obtain ⟨K,hK,hb⟩ := hb
  have limpt (s : D) : ∃ x : V, Tendsto (fun γ : C(D,V) => γ s) (U : Filter C(D,V)) (𝓝 x) := by
    obtain ⟨x,_,hx⟩ := hK.ultrafilter_le_nhds' (U.map (fun γ => γ s)) (by
      exact hb.mono (fun _ h => h s))
    exact ⟨x,hx⟩
  choose x hx using limpt
  refine Metric.cauchy_iff.mpr ⟨by infer_instance,?_⟩
  intro ε hε
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,h⟩ := he _ h4
  obtain ⟨A,ha⟩ := isCompact_univ.elim_finite_subcover (fun s : D => ball s δ)
    (fun _ => isOpen_ball) (fun t _ => mem_iUnion.mpr ⟨t,mem_ball_self hδ⟩)
  have hh : ∀ᶠ γ in (U : Filter C(D,V)), ∀ s ∈ A, dist (γ s) (x s) < ε/4 :=
    (eventually_all_finset A).mpr (fun s _ => (hx s).eventually (ball_mem_nhds _ h4))
  refine ⟨{γ : C(D,V) | (∀ s t, dist s t < δ → dist (γ s) (γ t) < ε/4) ∧ (∀ s ∈ A, dist (γ s) (x s) < ε/4)},h.and hh,?_⟩
  intro γ hγ η hη
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro t
  obtain ⟨s,hs⟩ := mem_iUnion.mp (ha (mem_univ t))
  obtain ⟨hs',ht⟩ := mem_iUnion.mp hs
  have h1 := dist_triangle (γ t) (γ s) (x s)
  have h2 := dist_triangle (η t) (η s) (x s)
  have h3 := dist_triangle_right (γ t) (η t) (x s)
  linarith only [h1,h2,h3,hγ.1 t s ht,hη.1 t s ht,hγ.2 s hs',hη.2 s hs']

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]

def collapse (U : Ultrafilter X) : X := lim (U : Filter X)

lemma collapse_continuous : ContinuousOn (collapse (X := X))
    {U : Ultrafilter X | Cauchy (U : Filter X)} := by
  intro U hU
  change Cauchy (U : Filter X) at hU
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hball : ball (collapse U) (ε/2) ∈ U :=
    hU.le_nhds_lim (ball_mem_nhds _ (half_pos hε))
  have hmem := (ultrafilter_isOpen_basic _).mem_nhds (show U ∈
    {V | ball (collapse U) (ε/2) ∈ V} from hball)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hmem,self_mem_nhdsWithin] with V hv hV
  change Cauchy (V : Filter X) at hV
  have hh : ∀ᶠ x in (V : Filter X), dist x (collapse U) < ε/2 := hv
  have ht : Tendsto id (V : Filter X) (𝓝 (collapse V)) := hV.le_nhds_lim
  exact (le_of_tendsto (ht.dist tendsto_const_nhds) (hh.mono fun _ h => h.le)).trans_lt
    (half_lt_self hε)

lemma collapse_measurable [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (Ultrafilter X)] [BorelSpace (Ultrafilter X)]
    {π : Measure (Ultrafilter X)} (h : ∀ᵐ U : Ultrafilter X ∂π, Cauchy (U : Filter X)) :
    AEMeasurable collapse π := by
  let s := {U : Ultrafilter X | Cauchy (U : Filter X)}
  have hn : NullMeasurableSet s π :=
    ⟨univ,MeasurableSet.univ,ae_eq_univ.mpr h⟩
  have hh := collapse_continuous.aemeasurable₀ hn
  have hr : π.restrict {U : Ultrafilter X | Cauchy (U : Filter X)} = π :=
    Measure.restrict_eq_self_of_ae_mem h
  rwa [hr] at hh

end ColdSheet.Three.Weak.SP
