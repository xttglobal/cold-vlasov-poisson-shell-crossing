/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Small

/-! Direct treatment up to a fixed multiple of distance plus softening. -/
noncomputable section
open MeasureTheory Set Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' L d R τ M C : ℝ} {p q : E}

lemma edge_power_scale (h : LinearData K χ X Y U w f t ε b B B')
    (hd : d ∈ Ioc (0:ℝ) 1) (hde : d ≤ ε) :
    powerWeight w t f ε ≤ (ε/d)*powerWeight w t f d := by
  have hy := h.2.2.2.2.1
  letI : Nonempty (w.interval t) := ⟨⟨t,right_mem_Icc.mpr hy.1.1⟩⟩
  refine ciSup_le fun s => ?_
  have h₁ : 1 ≤ ε/d := (one_le_div hd.1).mpr hde
  have ha : w.α s ≤ 1 :=
    (hy.2.2.2.2.2.2 s s.property).1.2.trans (hy.2.2.2.2.1.le.trans (by norm_num))
  have hh := near_rpow h₁ (a := w.α s)
    ⟨hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 s s.property).1.1,ha⟩ (hd.1.le.trans hde)
    (div_mul_cancel₀ ε hd.1.ne').ge hd.1
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg (f s))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_bound h hd.1.le hd.2 s.property) (zero_le_one.trans h₁)

lemma small_shift_smooth (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B') (hd : 0 < td p q) (hde : td p q ≤ ε)
    (hL : 1 ≤ L) (hR : 0 ≤ R) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hj : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (hr : ∀ s ∈ w.interval t, ∀ u, ‖recover (A Y s u)‖ ≤ R)
    (hl : ∀ s ∈ w.interval t, ∀ x y, td (Y.x s x) (Y.x s y) ≤ M * td x y)
    (hb : ∀ x y, |bump χ ε x - bump χ ε y| ≤ C/ε^4 * td x y)
    {D : ℝ} (hD : 0 ≤ D)
    (hc : (winMeasure w t).real (sourceBall (w.interval t) p (L*ε)) ≤ D*(L*ε)^3)
    {a : ℝ} (ha : a ≤ L * ε) :
    (∫ z in {z : ℝ × E | td z.2 p ≤ a}, ‖shiftTerm χ ε Y U f p q z‖ ∂winMeasure w t) ≤
      D*L^4*R*C*M*B*Λ w t f (td p q) := by
  have hB := h.2.2.1
  have he := hε.1
  have hL' := zero_le_one.trans hL
  have hP := powerWeight_nonneg w t f hd.le
  let A := (C/ε^4 * (M*td p q)) * (L*R*B*((ε/td p q)*powerWeight w t f (td p q)))
  have hA : 0 ≤ A := by unfold A; positivity
  have hm : MeasurableSet {z : ℝ × E | td z.2 p ≤ a} :=
    measurableSet_le (source_dist_cont p).measurable measurable_const
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  refine (on_support (T := sourceBall (w.interval t) p (L*ε)) hm
    (shift_integrable hχ hε h hj p q).norm hA ?_).trans ?_
  · filter_upwards [win_ae w t] with z hz hpos
    have hh : td z.2 p ≤ L*ε := le_trans hpos ha
    refine ⟨?_,fun _ => ⟨hz,hh⟩⟩
    by_cases hf : z ∈ far p q
    · rw [shiftTerm,indicator_of_mem hf,norm_smul,Real.norm_eq_abs]
      have hbp := hb (Y.x z.1 p - Y.x z.1 z.2) (Y.x z.1 q - Y.x z.1 z.2)
      rw [td_sub_right] at hbp
      refine mul_le_mul (hbp.trans (mul_le_mul_of_nonneg_left (hl _ hz p q) (by positivity)))
        ?_ (norm_nonneg _) (by positivity)
      refine (small_mean h hL hR hz (hr _ hz _) ⟨he,hε.2.le.trans (by norm_num)⟩ hh).trans ?_
      exact mul_le_mul_of_nonneg_left (edge_power_scale h ⟨hd,td_le_one _ _⟩ hde) (by positivity)
    rw [shiftTerm,indicator_of_notMem hf,norm_zero]
    exact hA
  · refine (mul_le_mul_of_nonneg_right hc hA).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_le_Λ w t f hd.le (td_le_one _ _))
      (by positivity : 0 ≤ D*L^4*R*C*M*B))
    unfold A
    exact le_of_eq (by field_simp)

theorem small_shift (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → ε ∈ Ioo (0:ℝ) (1/4) →
      LinearData K χ X Y U w f t ε b B B' → ∀ p q, 0 < td p q →
      (∫ z in {z : ℝ × E | td z.2 p ≤ M*(td p q+ε)}, ‖shiftTerm χ ε Y U f p q z‖ ∂winMeasure w t)
        ≤ C*B*Λ w t f (td p q) := by
  obtain ⟨δ₁,R,hδ₁,hR,hrec⟩ := recover_uniform hτ hc hi
  obtain ⟨δ₂,hδ₂,hprof⟩ := profile_bound hχ hτ hc hi
  obtain ⟨δ₃,D,hδ₃,hD,hcnt⟩ := source_count hτ hc hi
  obtain ⟨H,hH,hLip⟩ := class_lip hτ hc hi
  obtain ⟨A,hA,hb⟩ := bump_lip hχ
  obtain ⟨Q,hQ,hP⟩ := hprof 1 one_pos
  let δ := min (min δ₁ 1) (min δ₂ δ₃)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro M hM
  let L := 2*M+1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hL' := zero_lt_one.trans_le hL
  refine ⟨max (2*L*R*Q) (D*L^4*R*A*H),lt_max_of_lt_left (by positivity),?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen hε h p q hd
  have hy := h.2.2.2.2.1
  have hB := h.2.2.1
  have hΛ := (powerWeight_nonneg w t f hd.le).trans (weight_le_Λ w t f hd.le (td_le_one _ _))
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hsm
  have hr := hrec w Y t hw (le_min_iff.mp hs₁).1 hy
  have hj (s) (hs : s ∈ w.interval t) (u) := ((hr s hs).1 u).1
  have hr' (s) (hs : s ∈ w.interval t) (u) := ((hr s hs).1 u).2
  have hη' := (le_min_iff.mp hη).2
  rcases le_total ε (td p q) with hle | hle
  · have hp := hP w Y t hw (le_min_iff.mp hη').1 (le_min_iff.mp hs₂).1 hlen hy ε hε
      (td p q) ⟨hd,td_le_one _ _⟩
    have hpos : M*(td p q + ε) ≤ L*td p q := by
      unfold L
      linarith only [mul_le_mul_of_nonneg_left hle hM.le,hd]
    exact (small_shift_position hχ hε h hd hL hR.le hj hr' hp hpos).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) hΛ)
  · have hs := hcnt w Y t hw (le_min_iff.mp hη').2 (le_min_iff.mp hs₂).2 hlen hy (L*ε)
      (mul_pos hL' hε.1) p
    have hpos : M*(td p q + ε) ≤ L*ε := by
      unfold L
      linarith only [mul_le_mul_of_nonneg_left hle hM.le,hε.1]
    exact (small_shift_smooth hχ hε h hd hle hL hR.le hH hA.le hj hr'
      (hLip w Y t hw (le_min_iff.mp hs₁).2 hy) (hb ε hε) hD.le hs.1 hpos).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hΛ)

end ColdSheet.Three.Geometry
