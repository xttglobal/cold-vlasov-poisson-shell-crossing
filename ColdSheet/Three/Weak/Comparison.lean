/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Far
import ColdSheet.Three.Weak.Reduction

/-! # The comparison needed away from the smallest distances in §10.1 -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def mainCost (N : ℝ → ℝ → ℝ) (a L t : ℝ) :=
  let m := 1 + 1 / log L
  L * log L * (growthD N a m t + exp (-12*L)) + N m t / L^2

/-- Only the competitor force is truncated. The other term in farPeak is the
exact reference velocity increment. No small-distance error appears here. -/
def FarEstimate (K : Field) (φ : Potential) (X : Sheet) (T : ℝ) : Prop :=
  ∀ g, WeakSolution K g T → g 0 = initialLaw φ →
  ∀ M : ℝ, 0 < M → (∀ᵐ t ∂volume.restrict (Icc 0 T),
    spatial (g t) ≤ ENNReal.ofReal M • spatial (law X t)) →
  ∀ μ : Measure Trajectory, IsProbabilityMeasure μ →
    (∀ t ∈ Icc 0 T, μ.map (phase t) = g t) →
    (∀ᵐ γ ∂μ, IntegralCurve K g T γ) → μ.map label = dq →
  ∃ δ : ℝ, 0 < δ ∧ ∀ a b, 0 ≤ a → a < b → b ≤ T → b-a ≤ δ →
    (∀ᵐ γ ∂μ, Agree X a γ) →
    ∃ A L₀ : ℝ, 0 < A ∧ ∀ L : ℝ, L₀ ≤ L → ∀ t ∈ Icc a b,
      eLpNorm' (farPeak K X μ (exp (-12*L)) a t) (1 + 1 / log L) μ ≤
        ENNReal.ofReal (A * mainCost (moment μ (running X a)) a L t)

theorem mainCost_nonneg {a L t : ℝ} {N : ℝ → ℝ → ℝ}
    (hn : ∀ m u, 0 ≤ N m u) (hL : 1 ≤ L) :
    0 ≤ mainCost N a L t := by
  have hp := zero_le_one.trans hL
  exact add_nonneg (mul_nonneg (mul_nonneg hp (log_nonneg hL))
    (add_nonneg (integral_nonneg fun _ => hn _ _) (exp_pos _).le))
    (div_nonneg (hn _ _) (sq_nonneg _))

theorem exponent_range {L : ℝ} (hL : exp 1 ≤ L) : 1 + 1 / log L ∈ Icc (1:ℝ) 2 := by
  have hp := (exp_pos 1).trans_le hL
  have hl := (le_log_iff_exp_le hp).mpr hL
  have hh : 0 < log L := zero_lt_one.trans_le hl
  have hu := (div_le_one hh).mpr hl
  exact ⟨le_add_of_nonneg_right (div_nonneg zero_le_one hh.le),
    by linarith only [hu]⟩

private theorem combine {A C L a t : ℝ} {N : ℝ → ℝ → ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hL : 1 ≤ L) (hn : ∀ m u, 0 ≤ N m u)
    (h : N (1+1/log L) t ≤ A * mainCost N a L t + C * exp (-4*L)) :
    let m := 1 + 1 / log L
    N m t ≤ (A+C)*L*log L * (growthD N a m t + exp (-12*L)) +
      (A+C)/L^2 * N m t + (A+C) * exp (-4*L) := by
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (mainCost_nonneg hn hL))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (exp_pos _).le)).trans_eq ?_)
  unfold mainCost
  ring

theorem window_of_far {Γ K φ X T D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : BallCount X (Icc 0 T) D)
    (hf : FarEstimate K φ X T) : WindowEstimate K φ X T := by
  intro g hw h0 M hM hd μ hμ hl hcurves hq
  have hr := he.2.1.2.1
  obtain ⟨C,hC,hsmall⟩ := tiny_bound hg hr hT hD hc hl ENNReal.ofReal_ne_top hd
  obtain ⟨δ,hδ,hfar⟩ := hf g hw h0 M hM hd μ hμ hl hcurves hq
  refine ⟨δ,hδ,?_⟩
  intro a b ha hab hb hlen hag
  obtain ⟨A,L₀,hA,hh⟩ := hfar a b ha hab hb hlen hag
  refine ⟨A+C,max L₀ (exp 1),add_pos_of_pos_of_nonneg hA hC,?_⟩
  intro L hL t ht
  have hl₀ := (le_max_left _ _).trans hL
  have hle := (le_max_right _ _).trans hL
  have hL₁ := (one_le_exp_iff.mpr zero_le_one).trans hle
  have hm := exponent_range hle
  have hs := split_moment hg (exp_pos (-12*L)) hw hr.2.2.2 hl hcurves ha ht.1
    (ht.2.trans hb) hag hm.1
  have hu := hs.trans (add_le_add (hh L hl₀ t ht) (hsmall L hL₁ _ hm))
  have hn := moment_nonneg μ (running X a)
  have hm₀ : 0 ≤ mainCost (moment μ (running X a)) a L t := mainCost_nonneg hn hL₁
  rw [← ENNReal.ofReal_add (mul_nonneg hA.le hm₀) (mul_nonneg hC (exp_pos _).le)] at hu
  exact combine hA hC hL₁ hn (ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg hA.le hm₀) (mul_nonneg hC (exp_pos _).le)) hu)

end ColdSheet.Three.Weak
