/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Superposition
import ColdSheet.Three.Weak.PathWindow
import ColdSheet.Three.Weak.StaticPeak

/-! # Theorem A(iii), weak uniqueness under spatial domination

The time-growth argument uses only the L² endpoint bound proved from the
absolute inverse-square energy. The two analytic estimates and the Euclidean
superposition theorem below remain explicit hypotheses.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ColdSheet.Three

theorem weakUnique {Γ K φ X T} (hg : IsGreen Γ K) (he : Extension K φ X T) (hT : 0 < T)
    -- Hypothesis: §9.1, finiteness of the small-scale inverse-square energy.
    (hsmall : (∫⁻ t in Icc 0 T, Weak.smallEnergy (1/2) (spatial (law X t))) < ∞)
    -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
    (hat : Weak.EuclideanSuperposition)
    -- Hypothesis: §§9–10.1, the L^m comparison on short windows before absorption.
    (hraw : Weak.WindowEstimate K φ X T) :
    WeakUnique K φ X T :=
  Weak.reduction hg he hT hsmall (fun _ => Weak.superposition hat hg.measurable hT) hraw

/-- A single space-time ball count gives all the field integrability needed
for superposition and the endpoint second moment. -/
theorem weakUnique_of_ballCount {Γ K φ X T D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
    (hat : Weak.EuclideanSuperposition)
    -- Hypothesis: §§9–10.1, the L^m comparison on short windows before absorption.
    (hraw : Weak.WindowEstimate K φ X T) :
    WeakUnique K φ X T :=
  weakUnique hg he hT (Weak.smallForce_finite he.2.1.2.1 hT hD hc) hat hraw

/-- The small competitor distances and square moments are controlled by
BallCount. Only the estimate with the competitor truncated at exp(-12 L) remains. -/
theorem weakUnique_of_far {Γ K φ X T D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
    (hat : Weak.EuclideanSuperposition)
    -- Hypothesis: §§9–10.1, estimates for the truncated force increment.
    (hfar : Weak.FarEstimate K φ X T) :
    WeakUnique K φ X T :=
  weakUnique_of_ballCount hg he hT hD hc hat (Weak.window_of_far hg he hT hD hc hfar)

/-- The pair expansion, variable-radius Schur test, truncation, absorption and
growth argument are all included. The two estimates below no longer compare
the full nonlinear forces. -/
theorem weakUnique_of_estimates {Γ K φ X T D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
    (hat : Weak.EuclideanSuperposition)
    -- Hypothesis: §9.1, the positive row bound for the path and reference costs.
    (hrow : Weak.RowEstimate K X T)
    -- Hypothesis: §9.2–3, the signed primitive with independent cut-offs.
    (hsigned : Weak.SignedEstimate K X T) :
    WeakUnique K φ X T :=
  weakUnique_of_far hg he hT hD hc hat (Weak.far_of_estimates hg he hT hD hc hrow hsigned)

/-- Only reference-sheet estimates and the Euclidean superposition principle
remain. In particular the new hypotheses do not refer to any weak solution. -/
theorem weakUnique_of_path {Γ K φ X T D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
    (hat : Weak.EuclideanSuperposition)
    -- Hypothesis: §9.1, inverse-square cost of a moving observer near the reference sheet.
    (hpath : Weak.PathEstimate X T)
    -- Hypothesis: §9.2–3, the signed primitive with independent cut-offs.
    (hsigned : Weak.SignedEstimate K X T) :
    WeakUnique K φ X T :=
  weakUnique_of_estimates hg he hT hD hc hat (Weak.row_of_path he.2.1.2.1 hD hc hpath) hsigned

/-- In the crossing window the positive estimate follows from the same
geometry as the space-time count. Only superposition and the signed
operator bound remain. -/
theorem weakUnique_of_signed {Γ K φ R} (hg : IsGreen Γ K) (hτ : 0 < tStar K φ)
    (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T D : ℝ),
      w.τ = tStar K φ → w.η ≤ δ → w.C₀*w.h ≤ δ → 0 < w.h → w.h ≤ 1 →
      MapClass R X w T → Extension K φ X T → 0 < T → 0 ≤ D → BallCount X (Icc 0 T) D →
      -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
      Weak.EuclideanSuperposition →
      -- Hypothesis: §9.2–3, the signed primitive with independent cut-offs.
      Weak.SignedEstimate K X T → WeakUnique K φ X T := by
  obtain ⟨δ,hδ,hrow⟩ := Weak.row_window hτ hc hi
  refine ⟨δ,hδ,?_⟩
  intro w X T D hw hη hsm hh hh1 hm he hT hD hcount hat hsigned
  exact weakUnique_of_estimates hg he hT hD hcount hat
    (hrow w X T D hw hη hsm hh hh1 hm he hD hcount) hsigned

/-- The signed estimate can also be supplied just on time-independent
test vectors. The two Fubini steps and mixed-norm bound are included. -/
theorem weakUnique_of_static {Γ K φ R} (hg : IsGreen Γ K) (hτ : 0 < tStar K φ)
    (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T D : ℝ),
      w.τ = tStar K φ → w.η ≤ δ → w.C₀*w.h ≤ δ → 0 < w.h → w.h ≤ 1 →
      MapClass R X w T → Extension K φ X T → 0 < T → 0 ≤ D → BallCount X (Icc 0 T) D →
      -- Hypothesis: Ambrosio–Trevisan, arXiv:1505.05292v2, Theorem 7.4, p. 18, n = 9.
      Weak.EuclideanSuperposition →
      -- Hypothesis: §9.2–3 and the appendix, the signed maximal operator.
      Weak.StaticEstimate K X T → WeakUnique K φ X T := by
  obtain ⟨δ,hδ,h⟩ := weakUnique_of_signed hg hτ hc hi
  refine ⟨δ,hδ,?_⟩
  intro w X T D hw hη hsm hh hh1 hm he hT hD hcount hat hs
  exact h w X T D hw hη hsm hh hh1 hm he hT hD hcount hat
    (Weak.signed_of_static hg he.2.1.2.1 hs)

end ColdSheet.Three
