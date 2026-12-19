/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet

/-! Axiom report for the results of the paper. Run with `lake env lean Axioms.lean`. -/
open ColdSheet.Three

-- Theorems A and B, the Green function and the finite first crossing, for one kernel and with no hypotheses.
example : ∃ (Γ : Potential) (K : Field), IsGreen Γ K ∧ FirstCrossing K ∧ TheoremA K ∧ TheoremB K :=
  coldMatter
#print axioms coldMatter

-- The same theorems for any kernel with the properties of Section 2.
example {Γ : Potential} {K : Field} (hg : IsGreen Γ K) : FirstCrossing K := firstCrossing_complete hg
example {Γ : Potential} {K : Field} (hg : IsGreen Γ K) : TheoremA K := theoremA hg
example {Γ : Potential} {K : Field} (hg : IsGreen Γ K) : TheoremB K := theoremB hg
#print axioms greenExists
#print axioms firstCrossing_complete
#print axioms theoremA
#print axioms theoremB

-- Intermediate results named in the README.
#print axioms classicalInterval
#print axioms theoremA_regular
#print axioms Geometry.single_zero
#print axioms Geometry.ball_count_full
#print axioms Geometry.paired_local
#print axioms Weak.euclideanSuperposition
#print axioms Weak.window_estimate
#print axioms Density.root_scales
