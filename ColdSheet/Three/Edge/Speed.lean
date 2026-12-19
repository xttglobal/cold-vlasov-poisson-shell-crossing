/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Integral
import ColdSheet.Three.Cross.Integrable

/-! The change of the time weight in a paired contact. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X Y : Sheet} {w : Window}
  {U : ℝ → Field} {f : ℝ → ℝ} {t ε b B B' L d R τ M C β : ℝ} {p q : E}

lemma weight_on_annulus {r s W a : ℝ} (hr : 0 < r) (hs : s ∈ Icc (r/2) r)
    (hW : 0 ≤ W) (hd : 0 < d) (ha : 0 ≤ a) :
    min W (d/s) * s^a ≤ 2*(min W (d/r)*r^a) := by
  have hs' := (half_pos hr).trans_le hs.1
  have h₁ : min W (d/s) ≤ 2 * min W (d/r) := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hW (by norm_num)))
      ((min_le_right _ _).trans ((div_le_div_of_nonneg_left hd.le (half_pos hr) hs.1).trans_eq
        (by ring)))
  rw [← mul_assoc]
  exact mul_le_mul h₁ (Real.rpow_le_rpow hs'.le hs.2 ha) (by positivity) (by positivity)

theorem speedWeight_bound (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → β ≤ w.aMin → ε ∈ Ioo (0:ℝ) (1/4) →
      LinearData K χ X Y U w f t ε b B B' → ∀ p : E, ∀ d ∈ Ioc (0:ℝ) 1,
      (∫ z, speedWeightTerm χ ε Y w t f p d z ∂winMeasure w t) ≤
        C * (weightSup w t f^(1-w.aMax) * d ^ w.α t) := by
  obtain ⟨δ,D,hδ,hD,hcount⟩ := source_count hτ hc hi
  obtain ⟨A,hA,hbump⟩ := bump_bound hχ
  refine ⟨δ,hδ,?_⟩
  intro β hβ
  obtain ⟨L,hL,hint⟩ := endpoint_integral (K := K) (χ := χ) (X := X) hβ
  refine ⟨2*D*A*L,by positivity,?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen hb hε h p d hd
  have hy := h.2.2.2.2.1
  have hgi := speedWeight_integrable hχ hε h p hd.1
  refine hint w Y U f t ε b B B' hlen hb h p d (2*D*A) _ hd.1 (by positivity) hgi ?_ ?_
  · intro z hz
    exact indicator_of_notMem (show z ∉ {x : ℝ × E | d ≤ td x.2 p} from
      not_le.mpr (hz.trans_lt hd.1)) _
  intro r hr S hS hdist
  have hW := (weight_between h hlen).1
  have hr' := hr.1
  have hd' := hd.1
  have he := hε.1
  have hα := (hβ.trans_le hb).le.trans (hy.2.2.2.2.2.2 t (right_mem_Icc.mpr hy.1.1)).1.1
  let P := min (weightSup w t f) (d/r)*r^w.α t
  have hP : 0 ≤ P := by unfold P; positivity
  have hcount' := (hcount w Y t hw hη hsm hlen hy ε he p).2 r hr
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  refine (on_support (T := shell Y (w.interval t) p ε r) hS hgi
    (by positivity : 0 ≤ A/ε^3*(2*P)) ?_).trans ?_
  · filter_upwards [win_ae w t] with z hz hz'
    by_cases hm : d ≤ td z.2 p
    · rw [speedWeightTerm,indicator_of_mem (show z ∈ {x : ℝ × E | d ≤ td x.2 p} from hm)]
      have hi' := hbump ε he (Y.x z.1 p) (Y.x z.1 z.2)
      have hrz := hdist z hz'
      have hp := weight_on_annulus hr.1 hrz hW hd.1 hα
      have htd := td_nonneg z.2 p
      exact ⟨mul_le_mul hi'.1 hp (by positivity) (by positivity),
        fun hn => ⟨⟨hz,hi'.2 (fun hu => hn (by simp only [bumpValue,hu,abs_zero,zero_mul]))⟩,hrz⟩⟩
    rw [speedWeightTerm,indicator_of_notMem (show z ∉ {x : ℝ × E | d ≤ td x.2 p} from hm)]
    exact ⟨by positivity,fun h => False.elim (h rfl)⟩
  · refine (mul_le_mul_of_nonneg_right hcount' (by positivity : 0 ≤ A/ε^3*(2*P))).trans_eq ?_
    change D*ε^3*(A/ε^3*(2*P)) = 2*D*A*P
    field_simp

end ColdSheet.Three.Geometry
