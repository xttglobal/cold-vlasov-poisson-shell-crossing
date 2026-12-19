/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Power
import ColdSheet.Three.Cross.Shell

/-! # Integration of the time-translation cost -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry
variable {K : Field} {χ φ : Potential} {X Y : Sheet} {U : ℝ → Field}
  {w : Window} {f : ℝ → ℝ} {t ε b B B' r d τ : ℝ}

theorem speed_sum (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → w.aMax ≤ 1/4 →
      ε ∈ Ioo (0:ℝ) (1/4) → LinearData K χ X Y U w f t ε b B B' →
      ∀ p : E, ∀ d ∈ Ioc (0:ℝ) 1,
      (∫ z, speedTerm χ ε Y w t f p d z ∂winMeasure w t) ≤ C * Λ w t f d := by
  obtain ⟨δ,H,hδ,hH,hcount⟩ := source_count hτ hc hi
  obtain ⟨δ',hδ',hp⟩ := profile_bound hχ hτ hc hi
  obtain ⟨P,hP,hprof⟩ := hp 1 one_pos
  obtain ⟨A,hA,hbump⟩ := bump_bound hχ
  have hst := shellTotal_pos
  refine ⟨min δ δ',P+shellTotal*H*A,lt_min hδ hδ',by positivity,?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen ha he h p d hd
  have hy := h.2.2.2.2.1
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  obtain ⟨hη₁,hη₂⟩ := le_min_iff.mp hη
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hsm
  have hcnt := (hcount w Y t hw hη₁ hs₁ hlen hy ε he.1 p).2
  have hb := hprof w Y t hw hη₂ hs₂ hlen hy ε he d hd p
  let S := {z : ℝ × E | d ≤ td z.2 p}
  have hm : MeasurableSet S := measurableSet_le measurable_const (source_dist_cont p).measurable
  let v := S.indicator (fun z => |bumpValue χ ε Y p z|)
  have hv : Integrable v (winMeasure w t) := (bumpValue_integrable hχ he hy p).abs.indicator hm
  have hp' := powerWeight_nonneg w t f hd.1.le
  have hΛ := hp'.trans (weight_le_Λ w t f hd.1.le hd.2)
  have hv' : (∫ z, v z ∂winMeasure w t) ≤ P*(1-Real.log d) := by
    refine (integral_mono hv (profile_integrable hχ he one_pos hy p d) ?_).trans hb
    intro z
    by_cases hz : z ∈ S
    · have hr : d ≤ td z.2 p := hz
      have heq : capped 1 d (td z.2 p) = 1 :=
        min_eq_left (Real.one_le_rpow ((one_le_div hd.1).mpr hr) zero_le_one)
      simp only [v,indicator_of_mem hz,profile,heq,mul_one,le_refl]
    rw [show v z = 0 from indicator_of_notMem hz _]
    exact profile_nonneg hd.1 _ _ _ _ _
  let g z := speedTerm χ ε Y w t f p d z - powerWeight w t f d * v z
  have hi₁ := speed_integrable hχ he h ha p hd
  have hi₂ := hv.const_mul (powerWeight w t f d)
  have hig : Integrable g (winMeasure w t) := hi₁.sub hi₂
  have hsupp (z : ℝ × E) (hz : g z ≠ 0) : z ∈ S ∧ bumpValue χ ε Y p z ≠ 0 := by
    by_cases hs : z ∈ S
    · refine ⟨hs,fun h0 => hz ?_⟩
      unfold S at hs
      simp only [g,speedTerm,v,S,indicator_of_mem hs,h0,abs_zero,zero_mul,mul_zero,sub_zero]
    unfold S at hs
    exact False.elim (hz (by simp only [g,speedTerm,v,S,indicator_of_notMem hs,mul_zero,sub_zero]))
  have hg : (∫ z, g z ∂winMeasure w t) ≤ shellTotal*H*(A * Λ w t f d) := by
    refine decay_sum hd he.1 hH.le (mul_nonneg hA.le hΛ) hig (source_dist_cont p).measurable
      (fun z => td_le_one _ _) ?_ ?_
    · refine Eventually.of_forall fun z hz => ?_
      have hs := (hsupp z hz).1
      refine ⟨hs,?_⟩
      unfold S at hs
      simp only [g,speedTerm,v,S,indicator_of_mem hs]
      have ht := mul_le_mul_of_nonneg_left (speedPoint h ha hd.1 hs (td_le_one _ _))
        (abs_nonneg (bumpValue χ ε Y p z))
      have hmul := mul_le_mul_of_nonneg_right (hbump ε he.1 (Y.x z.1 p) (Y.x z.1 z.2)).1
        (mul_nonneg hΛ (Real.rpow_nonneg (div_nonneg hd.1.le (td_nonneg z.2 p)) (1/12:ℝ)))
      change |bumpValue χ ε Y p z| * _ ≤ _ at hmul
      simp only [div_eq_mul_inv] at ht hmul ⊢
      linarith only [ht,hmul]
    intro R hR
    refine ⟨_,hcnt R hR,?_⟩
    filter_upwards [win_ae w t] with z hz hmem hne
    exact ⟨⟨hz,(hbump ε he.1 _ _).2 (hsupp z hne).2⟩,hmem⟩
  unfold g at hg
  rw [integral_sub hi₁ hi₂,integral_const_mul] at hg
  refine (sub_le_iff_le_add.mp hg).trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hv' hp')).trans_eq ?_)
  unfold Λ powerWeight
  ring

end ColdSheet.Three.Geometry
