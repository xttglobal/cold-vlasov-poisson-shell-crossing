/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Complete

/-! # The first crossing and regularity up to it

The restart theorem is used only to show that the infimum of the Jacobian
tends to zero. The endpoint regularity argument uses only the existence of
the maximal interval and the transverse rank assumption. -/
namespace ColdSheet.Three
variable {Γ : Potential} {K : Field}

/-- The infimum in the statement of FirstCrossing is an attained minimum
on a closed fundamental cube at each time in the classical interval. -/
theorem jacobian_minimum {φ : Potential} {X : Sheet} {T t : ℝ}
    (hX : Classical K φ X (Set.Ico 0 T)) (ht : t ∈ Set.Ico 0 T) :
    ∃ q ∈ cube, J X t q = ⨅ p, J X t p := by
  obtain ⟨q,hq,hm⟩ := isCompact_cube.exists_isMinOn ⟨_,rep_mem 0⟩
    (jac_smooth (slice_smooth hX.1.2.2.1 ht)).continuous.continuousOn
  have hl (p : E) : J X t q ≤ J X t p :=
    (hm (rep_mem (proj p))).trans_eq ((hX.1.2.1 t ht).1.jac_periodic _ _ (proj_rep (proj p)))
  exact ⟨q,hq,le_antisymm (le_ciInf hl)
    (ciInf_le ⟨J X t q,Set.forall_mem_range.mpr hl⟩ q)⟩

theorem before (hg : IsGreen Γ K) : Before K :=
  before_crossing hg

end ColdSheet.Three
