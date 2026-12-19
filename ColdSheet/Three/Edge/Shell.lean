/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Mass
import ColdSheet.Three.Edge.Start
import ColdSheet.Three.Edge.Integral

/-! The initial co-Lipschitz estimate bounds the weight by (ε+d)/r.
The restricted mass cancels ε even when d is much smaller than ε. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' L d R τ M C β A r H W D : ℝ} {p q : E}

lemma edge_cancel (hW : 0 ≤ W) (hL : 1 ≤ L) (hr : 0 < r) (hd : 0 < d) (he : 0 < ε) :
    min ε d * min W (L*(ε+d)/r) ≤ 2*L*ε * min W (d/r) := by
  have hL' := zero_lt_one.trans_le hL
  have hpos : 0 ≤ min ε d := le_min he.le hd.le
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*L*ε)]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hpos).trans ?_
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (le_mul_of_one_le_left he.le (by linarith only [hL]))) hW
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc]
    have ha := mul_le_mul_of_nonneg_right (min_le_right ε d) he.le
    have hb := mul_le_mul_of_nonneg_right (min_le_left ε d) hd.le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ha hb) hL'.le
    exact div_le_div_of_nonneg_right (by linarith only [hsum]) hr.le

lemma edge_weight_bound (h : LinearData K χ X Y U w f t ε b B B')
    (hr : 0 < r) (he : 0 < ε) (hd : 0 < d) (hM : 0 < M) (hH : H ≤ L) (hL : 2*M ≤ L)
    (hstart : ∀ z ∈ shell Y (w.interval t) q ε r,
      (z.1-w.start)*td z.2 q ≤ M*d → w.h*r ≤ H*(ε+d))
    {z : ℝ × E} (hz : z ∈ shell Y (w.interval t) q ε r)
    (hz' : z ∈ edgeRegion w t q d M) :
    |f z.1| ≤ min (weightSup w t f) (L*(ε+d)/r) := by
  obtain ⟨hf,hf'⟩ := weight_both h hz.1.1
  refine le_min hf ((le_div_iff₀ hr).mpr ?_)
  change min (z.1-w.start) (t-z.1) * td z.2 q ≤ M*d at hz'
  rw [min_mul_of_nonneg _ _ (td_nonneg z.2 q),min_le_iff] at hz'
  rcases hz' with h₁|h₂
  · have hW : weightSup w t f ≤ w.h := h.2.2.2.2.2.2.2.2.2.2
    exact (mul_le_mul_of_nonneg_right (hf.trans hW) hr.le).trans
      ((hstart z hz h₁).trans (mul_le_mul_of_nonneg_right hH (by positivity)))
  · have hsmall := (mul_le_mul_of_nonneg_right hf' (td_nonneg z.2 q)).trans h₂
    refine le_trans ?_ (mul_le_mul hL (le_add_of_nonneg_left he.le) hd.le
      ((by positivity : 0 < 2*M).le.trans hL))
    linarith only [hsmall,mul_le_mul_of_nonneg_left hz.2.1 (abs_nonneg (f z.1))]

lemma edge_shell (h : LinearData K χ X Y U w f t ε b B B')
    (hr : 0 < r) (he : 0 < ε) (hd : 0 < d) (hM : 0 < M) (hH : H ≤ L) (hL : 2*M ≤ L)
    (hL1 : 1 ≤ L) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hi : Integrable (edgeTerm χ ε Y w t f q d M) (winMeasure w t))
    (hbump : ∀ x y : E, |bump χ ε (x-y)| ≤ A/ε^3 ∧ (bump χ ε (x-y) ≠ 0 → td y x ≤ ε))
    (hstart : ∀ z ∈ shell Y (w.interval t) q ε r,
      (z.1-w.start)*td z.2 q ≤ M*d → w.h*r ≤ H*(ε+d))
    (hcnt : (winMeasure w t).real (shell Y (w.interval t) q ε r ∩ edgeRegion w t q d M) ≤
      D * min ε d * ε^2)
    (S : Set (ℝ × E)) (hS : MeasurableSet S) (hs : ∀ z ∈ S, td z.2 q ∈ Icc (r/2) r) :
    (∫ z in S, edgeTerm χ ε Y w t f q d M z ∂winMeasure w t) ≤
      2*L*D*A * (min (weightSup w t f) (d/r) * r^w.α t) := by
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  have hW : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  have hL' := zero_lt_one.trans_le hL1
  let F := min (weightSup w t f) (L*(ε+d)/r)
  have hF : 0 ≤ F := by unfold F; positivity
  have hy := h.2.2.2.2.1
  have ha := hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 t (right_mem_Icc.mpr hy.1.1)).1.1
  have hc : 0 ≤ A/ε^3 * F * r^w.α t := by positivity
  refine (on_support (T := shell Y (w.interval t) q ε r ∩ edgeRegion w t q d M)
    hS hi hc ?_).trans ?_
  · filter_upwards [win_ae w t] with z hz hmem
    by_cases hne : edgeTerm χ ε Y w t f q d M z = 0
    · rw [hne]
      exact ⟨hc,fun h => False.elim (h rfl)⟩
    have he' : z ∈ edgeRegion w t q d M := by
      by_contra hn
      exact hne (indicator_of_notMem hn _)
    have hh := hbump (Y.x z.1 q) (Y.x z.1 z.2)
    have hnear : z ∈ shell Y (w.interval t) q ε r := by
      refine ⟨⟨hz,hh.2 ?_⟩,hs z hmem⟩
      intro hzero
      exact hne (by rw [edgeTerm,indicator_of_mem he']; simp only [bumpValue,hzero,abs_zero,zero_mul])
    refine ⟨?_,fun _ => ⟨hnear,he'⟩⟩
    rw [edgeTerm,indicator_of_mem he']
    have hf : |f z.1| ≤ F := edge_weight_bound h hr he hd hM hH hL hstart hnear he'
    exact mul_le_mul (mul_le_mul hh.1 hf (abs_nonneg _) (by positivity))
      (Real.rpow_le_rpow (td_nonneg _ _) (hs z hmem).2 ha) (Real.rpow_nonneg (td_nonneg _ _) _)
        (by positivity)
  · refine (mul_le_mul_of_nonneg_right hcnt hc).trans ?_
    have hcost := edge_cancel hW hL1 hr hd he
    have hmul : 0 ≤ D*A*r^w.α t/ε := by positivity
    calc
      _ = D*A*r^w.α t/ε * (min ε d * F) := by field_simp
      _ ≤ D*A*r^w.α t/ε * (2*L*ε * min (weightSup w t f) (d/r)) :=
        mul_le_mul_of_nonneg_left hcost hmul
      _ = _ := by field_simp

end ColdSheet.Three.Geometry
