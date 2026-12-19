/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Start
import ColdSheet.Three.Before.Continuation
import ColdSheet.Three.Before.Layer

/-! # Maximal finite classical interval and uniform transverse rank -/
noncomputable section
open Set
namespace ColdSheet.Three
variable {Γ φ : Potential} {K : Field}

theorem classicalInterval (hg : IsGreen Γ K) (hφ : Datum φ) :
    BddAbove (times K φ) ∧ 0 < tStar K φ ∧
      ∃ X, Classical K φ X (Ico 0 (tStar K φ)) ∧
        ∀ S Y, Classical K φ Y (Ico 0 S) → ∀ t ∈ Ico 0 S,
          X.x t = Y.x t ∧ X.v t = Y.v t := by
  have hb := boundedTimes hg hφ
  obtain ⟨ht,X,hX⟩ := maximal_classical (classicalStart hg φ hφ) hb (classicalAgreement hg)
  refine ⟨hb,ht,X,hX,?_⟩
  intro S Y hY t h
  have hs : S ≤ tStar K φ := le_csSup hb ⟨h.1.trans_lt h.2,Y,hY⟩
  exact classicalAgreement hg _ _ _ _ hX hY t ⟨h.1,h.2.trans_le hs⟩ h

theorem classicalBounds (hg : IsGreen Γ K) (hφ : InG K φ) :
    0 < tStar K φ ∧ ∃ (X : Sheet) (c M m : ℝ), Classical K φ X (Ico 0 (tStar K φ)) ∧
      0 < c ∧ 0 < M ∧ 0 < m ∧ ∀ t ∈ Ico 0 (tStar K φ), ∀ q,
        c*(tStar K φ-t) ≤ J X t q ∧ ‖A X t q‖ ≤ M ∧ m ≤ σ₂ (A X t q) := by
  obtain ⟨_,hτ,X,hx,_⟩ := classicalInterval hg hφ.1
  have hj := jacobian_lower hg hφ hx hτ
  obtain ⟨M,hM,hm⟩ := bounded_deformation hg hφ.1 hτ hx hj
  obtain ⟨m,h₀,h₁⟩ := all_rank_margin hφ hx hm
  obtain ⟨c,hc,hj'⟩ := hj
  exact ⟨hτ,X,c,M,m,hx,hc,hM,h₀,fun t ht q => ⟨hj' t ht q,hm t ht q,h₁ t ht q⟩⟩

end ColdSheet.Three
