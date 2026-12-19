/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Endpoint

/-! The set of times of smooth dependence on labels has open equivalence
classes. This argument works up to both ends of a closed time interval. -/
noncomputable section
open Set Filter ColdSheet.Three.Soft
open scoped Topology ContDiff
namespace ColdSheet.Three.Local

variable {H Q : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {S : Set H} {f : H → H} {T : ℝ} {u : Q → ℝ → H}

theorem smooth_labels_on (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hu : ∀ q, Solves f T (u q))
    (hs : ∀ q, MapsTo (u q) (Icc 0 T) S)
    (h0 : ContDiff ℝ ∞ (fun q => u q 0)) {t : ℝ} (ht : t ∈ Icc 0 T) (q : Q) :
    ContDiffAt ℝ ∞ (fun r => u r t) q := by
  let P := fun t => ContDiffAt ℝ ∞ (fun r => u r t) q
  suffices h : P 0 → P t from h h0.contDiffAt
  refine isPreconnected_Icc.induction₂' (fun a b => P a → P b) ?_
    (fun _ _ _ _ _ _ hab hbc => hbc ∘ hab) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  intro x hx
  obtain ⟨U,F,hU,hxU,hF,he⟩ := endpoint_on ho hf (hs q hx)
  have hp {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
      (hab : (b-a, u q a) ∈ U) (h : P a) : P b := by
    have hg : ContDiffAt ℝ ∞ (fun r => (b-a, u r a)) q := contDiffAt_const.prodMk h
    refine ((hF _ hab |>.contDiffAt (hU.mem_nhds hab)).comp q hg).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hab)] with r hr
    exact (he (hu r) (hs r) ha hb hr).symm
  have h₁ : ContinuousWithinAt (fun y => (y-x,u q x)) (Icc 0 T) x :=
    (continuousWithinAt_id.sub continuousWithinAt_const).prodMk continuousWithinAt_const
  have h₂ : ContinuousWithinAt (fun y => (x-y,u q y)) (Icc 0 T) x :=
    (continuousWithinAt_const.sub continuousWithinAt_id).prodMk ((hu q).cont x hx)
  have hmem : U ∈ 𝓝 (x-x,u q x) := by rw [sub_self]; exact hU.mem_nhds hxU
  filter_upwards [self_mem_nhdsWithin,h₁.preimage_mem_nhdsWithin hmem,
    h₂.preimage_mem_nhdsWithin hmem] with y hy hy₁ hy₂
  exact ⟨hp hx hy hy₁, hp hy hx hy₂⟩

theorem joint_smooth_on (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hu : ∀ q, Solves f T (u q))
    (hs : ∀ q, MapsTo (u q) (Icc 0 T) S)
    (h0 : ContDiff ℝ ∞ (fun q => u q 0)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Q => u p.2 p.1) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t,q⟩ ⟨ht,_⟩
  obtain ⟨U,F,hU,htU,hF,he⟩ := endpoint_on ho hf (hs q ht)
  have hg : ContDiffAt ℝ ∞ (fun p : ℝ × Q => (p.1-t, u p.2 t)) (t,q) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk
      ((smooth_labels_on ho hf hu hs h0 ht q).comp (t,q) contDiffAt_snd)
  have hmem : (t-t,u q t) ∈ U := by rwa [sub_self]
  have h := (hF _ hmem |>.contDiffAt (hU.mem_nhds hmem)).comp (t,q) hg
  refine h.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨ht,mem_univ _⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hmem))] with p hp hp'
  exact (he (hu p.2) (hs p.2) ht hp.1 hp').symm

end ColdSheet.Three.Local
