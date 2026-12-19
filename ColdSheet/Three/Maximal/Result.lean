/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Far
import ColdSheet.Three.Maximal.Fixed
import ColdSheet.Three.Primitive.Result
import ColdSheet.Three.Weak.PathWindow

noncomputable section
open MeasureTheory Filter Set Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

private theorem combine_two {A C L a t : ℝ} {N : ℝ → ℝ → ℝ}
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

theorem window_of_two {Γ K φ X T D} (hg : IsGreen Γ K) (he : Extension K φ X T)
    (hT : 0 < T) (hD : 0 ≤ D) (hb : BallCount X (Icc 0 T) D)
    (hf : FarWindowTwo K X T) : WindowEstimate K φ X T := by
  intro g hw h0 M hM hd μ hμ hl hc hq
  have hr := he.2.1.2.1
  have hen := reference_energy hg hr (smallForce_finite hr hT hD hb)
  have hl₀ := (hl 0 ⟨le_rfl,hT.le⟩).trans (h0.trans (law_initial he.2.1.1).symm)
  have hag0 := (initial_coupling hr hT.le he.2.1.1 hl₀).2
  obtain ⟨C,hC,hsmall⟩ := tiny_bound hg hr hT hD hb hl ENNReal.ofReal_ne_top hd
  obtain ⟨δ,hδ,hfar⟩ := hf g M hM hd μ hμ hl hc hq
  refine ⟨δ,hδ,?_⟩
  intro a b ha hab hb' hlen hag
  obtain ⟨A,L₀,hA,hh⟩ := hfar a b ha hab hb' hlen hag
  have hmem (t) (ht : t ∈ Icc a b) := running_memLp hg.measurable hr ha ht.1
    (ht.2.trans hb') hl hag0 hc ENNReal.ofReal_ne_top hd hen
  refine ⟨1,exp 1,zero_lt_one,raw_of_fixed (L₀ := max L₀ 1) ha hab hb' hr
    (hmem b ⟨hab.le,le_rfl⟩) (add_pos_of_pos_of_nonneg hA hC) hc hag ?_⟩
  intro L hL t ht
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hL
  have hs := split_moment hg (exp_pos (-12*L)) hw hr.2.2.2 hl hc ha ht.1
    (ht.2.trans hb') hag (by norm_num : (1:ℝ) ≤ 2)
  have hu := hs.trans (add_le_add (hh L h₀ t ht (hmem t ht)) (hsmall L h₁ 2 ⟨by norm_num,le_rfl⟩))
  let N := fun _ : ℝ => moment μ (running X a) 2
  have hn : ∀ m u, 0 ≤ N m u := fun _ _ => ENNReal.toReal_nonneg
  have hmain : 0 ≤ mainCost N a L t := mainCost_nonneg hn h₁
  rw [← ENNReal.ofReal_add (mul_nonneg hA.le hmain) (mul_nonneg hC (exp_pos _).le)] at hu
  exact combine_two (N := N) (a := a) (t := t) hA hC h₁ hn (ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg hA.le hmain) (mul_nonneg hC (exp_pos _).le)) hu)

theorem window_estimate {Γ φ : Potential} {K : Field} {R : Sheet}
    (hg : IsGreen Γ K) (hφ : InG K φ) (hτ : 0 < tStar K φ)
    (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (X : Sheet) (T D : ℝ),
      w.τ = tStar K φ → w.η ≤ δ → w.C₀*w.h ≤ δ → 0 < w.h → w.h ≤ 1 →
      MapClass R X w T → Extension K φ X T → tStar K φ < T → 0 < D →
      BallCount X (Icc 0 T) D → WindowEstimate K φ X T := by
  obtain ⟨δ,hδ,hr⟩ := row_window hτ hc hi
  obtain ⟨ε,hε,ho⟩ := observation_estimate hg φ hφ R hc hi
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro w X T D hw hη hsm hh hh₁ hm he ht hD hb
  have hT := hτ.trans ht
  have hrow := hr w X T D hw (hη.trans (min_le_left _ _)) (hsm.trans (min_le_left _ _))
    hh hh₁ hm he hD.le hb
  have hobs := ho w X T D hw (hη.trans (min_le_right _ _)) (hsm.trans (min_le_right _ _))
    hh hh₁ hm he ht hD hb
  exact window_of_two hg he hT hD.le hb (far_window_two hg he hT hD hb hrow hobs)

end ColdSheet.Three.Weak
