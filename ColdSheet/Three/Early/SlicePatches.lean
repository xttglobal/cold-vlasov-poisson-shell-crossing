/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SlicePatchesBase
import ColdSheet.Three.Geometry.Foot
import ColdSheet.Three.Window.Partition

/-! # A uniform bound on the softened force through the crossing -/
noncomputable section
open Set
namespace ColdSheet.Three.Early
open Geometry

variable {Γ χ φ : Potential} {K : Field} {R : Sheet} {τ : ℝ}

theorem crossing_force (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < τ) (hc : Classical K φ R (Ico 0 τ)) (hi : Inputs R τ)
    {β H : ℝ} (hβ : β ∈ Ioc (0:ℝ) 1) (hH : 0 < H) :
    ∃ δ G : ℝ, 0 < δ ∧ 0 < G ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ),
      w.τ = τ → w.C₀*w.h ≤ δ → β ≤ w.aMin → w.BStar ≤ H → MapClass R Y w t →
      ∀ s ∈ w.interval t, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ q,
        ‖F (softened K χ ε) (Y.x s) q‖ ≤ G/2 := by
  choose i k r δ hk hr hδ hlocal using local_slice hτ hc hi
  obtain ⟨n,p,W,L,hL,hp,hw,hsupp⟩ := Bootstrap.partition r hr hβ
  refine finite_charts_force hg hχ hβ hH hL hp hw ?_
  intro j
  refine ⟨i (p j),k (p j),δ (p j),(hk (p j)).1,hδ (p j),?_⟩
  intro w Y t hwτ hd hy s hs x q
  obtain ⟨c,hc'⟩ := hlocal (p j) w Y t hwτ hd hy s hs x q
  refine ⟨c,?_⟩
  intro P y z hz
  exact hc' z (hz.imp (fun h => (hsupp j _ h).le) (fun h => (hsupp j _ h).le))

end ColdSheet.Three.Early
