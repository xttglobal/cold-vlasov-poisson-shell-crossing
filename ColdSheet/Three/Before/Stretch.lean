/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Reflection
import ColdSheet.Three.Before.Quadrature
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A universal power bound on the largest singular value

Even before imposing a lower bound on the Jacobian, the Raychaudhuri
equation controls stretching. Pair the strain with a reflection and
differentiate the logarithm of the length in a fixed material direction. -/
noncomputable section
open Set Real ColdSheet.Rank2
open scoped RealInnerProductSpace
namespace ColdSheet.Three
open BeforeTime
variable {K : Field} {φ Γ : Potential} {X : Sheet} {t T : ℝ}

private lemma theta_length {M V H : ℝ → M3} (h : LabelFlow M V H T)
    {Q F : ℝ → ℝ} (hc : ContinuousOn Q (Ico 0 T))
    (hp : ∀ s ∈ Ico 0 T, 0 < Q s) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt Q (F s) s)
    (hb : ∀ s ∈ Ioo 0 T, F s / Q s ≤ (T-s)*LabelFlow.sq (LabelFlow.S M V s) +
      (LabelFlow.S M V s).trace + 3/4/(T-s))
    (h₀ : Q 0 = 1) (ht : t ∈ Ico 0 T) :
    log (Q t) + 3/4 * log (T-t) ≤
      T * (V 0).trace + 3/4 * log T + T^2/2 + 3 + √3*T := by
  let θ := fun s => (LabelFlow.S M V s).trace
  let θ' := fun s => 1-1/(M s).det-LabelFlow.sq (LabelFlow.S M V s)
  have hθ : ∀ s ∈ Ioo 0 T, HasDerivAt θ (θ' s) s := fun _ hs => h.deriv_theta hs
  have hle := theta_lower h.contA.det h.contS.trace h.pos (fun _ hs => h.deriv_det hs) hθ
    (fun s hs => by
      dsimp [θ']
      linarith only [one_div_pos.mpr (h.pos s ⟨hs.1.le,hs.2⟩),
        LabelFlow.trace_sq_le (LabelFlow.S M V s)]) ht
  have hs : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have ho : Ioo 0 t ⊆ Ioo 0 T := fun _ h => ⟨h.1,h.2.trans ht.2⟩
  have hl := le_of_deriv_nonpos
    (f := fun u => log (Q u)+(T-u)*θ u+3/4*log (T-u)+(T-u)^2/2)
    (f' := fun u => F u/Q u - θ u + (T-u)*θ' u - 3/4/(T-u) - (T-u)) ht.1
    (by
      have c : ContinuousOn (fun u => T-u) (Icc 0 t) := continuousOn_const.sub continuousOn_id
      exact ((((hc.mono hs).log fun u hu => (hp _ (hs hu)).ne').add
        (c.mul (h.contS.trace.mono hs))).add
        ((c.log fun u hu => (sub_pos.mpr (hs hu).2).ne').const_mul (3/4))).add
          ((c.pow 2).div_const 2))
    (by
      intro u hu
      have d := (hasDerivAt_id' u).const_sub T
      have hn := (sub_pos.mpr (ho hu).2).ne'
      refine (((((hd u (ho hu)).log (hp _ (hs (Ioo_subset_Icc_self hu))).ne').add
        (d.mul (hθ u (ho hu)))).add ((d.log hn).const_mul (3/4))).add
          ((d.pow 2).div_const 2)).congr_deriv ?_
      ring)
    (by
      intro u hu
      have hn := (sub_pos.mpr (ho hu).2).le
      dsimp only [θ,θ']
      linarith only [hb _ (ho hu),mul_nonneg hn (one_div_pos.mpr (h.pos _
        (hs (Ioo_subset_Icc_self hu)))).le])
  dsimp [θ,LabelFlow.S] at hl
  rw [h₀,log_one,sub_zero,h.init,inv_one,Matrix.mul_one] at hl
  dsimp only [LabelFlow.S] at hle
  linarith only [hl,hle,sq_nonneg (T-t),mul_nonneg (sqrt_nonneg 3) ht.1]

theorem stretch_bound (hg : IsGreen Γ K) (hφ : Datum φ) (hX : Classical K φ X (Ico 0 T)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ico 0 T, ∀ q, ‖A X t q‖ ≤ M * (T-t)^(-(3:ℝ)/8) := by
  obtain ⟨Θ,hΘ⟩ := lap_bound hφ.1.1 hφ.1.2.1
  let c := T*Θ + 3/4*log T+T^2/2+3+√3*T
  refine ⟨exp (c/2),exp_pos _,fun t ht q => ?_⟩
  have hτ := sub_pos.mpr ht.2
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  obtain ⟨H,h⟩ := hX.labelFlow hφ.1.2.1 (tidalIdentity hg) q
  have hn (s) (hs : s ∈ Ico 0 T) : 0 < ‖A X s q v‖ := by
    obtain ⟨L,hL⟩ := equiv_derivative (slice_smooth hX.1.2.2.1 hs) (hX.2 s hs) q
    rw [A,hL.fderiv]
    exact norm_pos_iff.mpr (L.map_ne_zero_iff.mpr
      (norm_pos_iff.mp (show 0 < ‖v‖ by rw [hv]; exact one_pos)))
  have hq (s) (hs : s ∈ Ico 0 T) := pow_pos (hn s hs) 2
  have he := theta_length h (Q := fun s => ‖A X s q v‖^2)
    (F := fun s => 2 * ⟪A X s q v,DV X s q v⟫)
    (((cont_time hX.1.continuous_A q).clm_apply continuousOn_const).norm.pow 2) hq
    (fun s hs => (hX.1.deriv_A hs q v).norm_sq)
    (fun s hs => strain_direction _ _ _ (h.pos s ⟨hs.1.le,hs.2⟩)
      (hq s ⟨hs.1.le,hs.2⟩) (sub_pos.mpr hs.2))
    (by rw [A,hX.1.1.1,fderiv_id]; exact (congrArg (· ^ 2) hv).trans (one_pow _)) ht
  rw [initial_vPath hX.1.1,log_pow,Nat.cast_ofNat] at he
  have hb : log ‖A X t q v‖ ≤ c/2 + log (T-t)* (-(3:ℝ)/8) := by
    unfold c
    linarith only [he,mul_le_mul_of_nonneg_left (hΘ q) (ht.1.trans ht.2.le)]
  rw [rpow_def_of_pos hτ,← exp_add]
  exact (exp_log (hn t ht)).symm.le.trans (exp_le_exp.mpr hb)

end ColdSheet.Three
