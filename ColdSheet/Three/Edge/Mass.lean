/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Edge.Strip
import ColdSheet.Three.Edge.Term

/-! A boundary layer has mass at most its width times a quadratic slice bound. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {t ε r d D H τ M : ℝ} {q : E}

lemma edge_early_or_late (hr : 0 < r) {z : ℝ × E}
    (hz : z ∈ shell Y (w.interval t) q ε r) (he : z ∈ edgeRegion w t q d M) :
    z.1-w.start ≤ 2*M*d/r ∨ t-z.1 ≤ 2*M*d/r := by
  have h₁ := hz.1.1
  have hpos := le_min (sub_nonneg.mpr h₁.1) (sub_nonneg.mpr h₁.2)
  have h := (mul_le_mul_of_nonneg_left hz.2.1 hpos).trans
    (show min (z.1-w.start) (t-z.1) * td z.2 q ≤ M*d from he)
  rw [← min_le_iff,le_div_iff₀ hr]
  linarith only [h]

lemma edge_union_count (hr : 0 < r) (hd : 0 < d) (hM : 0 < M)
    (hs : ∀ S ⊆ shell Y (w.interval t) q ε r,
      (∀ x ∈ S, ∀ y ∈ S, |x.1-y.1| ≤ 2*M*d/r) →
        (winMeasure w t).real S ≤ D * (2*M*d) * ε^2) :
    (winMeasure w t).real (shell Y (w.interval t) q ε r ∩ edgeRegion w t q d M) ≤
      4*M*D*d*ε^2 := by
  let S := shell Y (w.interval t) q ε r
  let a := 2*M*d/r
  let U := {z : ℝ × E | z ∈ S ∧ z.1-w.start ≤ a}
  let V := {z : ℝ × E | z ∈ S ∧ t-z.1 ≤ a}
  have hsub : S ∩ edgeRegion w t q d M ⊆ U ∪ V := by
    intro z hz
    exact (edge_early_or_late hr hz.1 hz.2).imp (fun h => ⟨hz.1,h⟩) (fun h => ⟨hz.1,h⟩)
  have hu : (winMeasure w t).real U ≤ D*(2*M*d)*ε^2 := by
    refine hs U (fun _ hz => hz.1) ?_
    intro x hx y hy
    change |x.1-y.1| ≤ a
    exact abs_le.mpr ⟨by linarith only [hy.2,hx.1.1.1.1],by linarith only [hx.2,hy.1.1.1.1]⟩
  have hv : (winMeasure w t).real V ≤ D*(2*M*d)*ε^2 := by
    refine hs V (fun _ hz => hz.1) ?_
    intro x hx y hy
    change |x.1-y.1| ≤ a
    exact abs_le.mpr ⟨by linarith only [hx.2,hy.1.1.1.2],by linarith only [hy.2,hx.1.1.1.2]⟩
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hu hv).trans_eq (by ring)))

theorem edge_mass (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℝ, 0 < M → ∃ H : ℝ, 0 < H ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ →
      w.h ≤ 1 → MapClass X Y w t → ∀ (q : E) (r : ℝ), r ∈ Ioc (0:ℝ) 1 →
      ∀ ε d : ℝ, 0 < ε → 0 < d →
      (winMeasure w t).real (shell Y (w.interval t) q ε r ∩ edgeRegion w t q d M) ≤
        H * min ε d * ε^2 := by
  obtain ⟨δ₁,C,hδ₁,hC,hcnt⟩ := source_count hτ hc hi
  obtain ⟨δ₂,D,hδ₂,hD,hstrip⟩ := strip_count_all hτ hc hi
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro M hM
  refine ⟨max C (4*M*D),lt_max_of_lt_left hC,?_⟩
  intro w Y t hw hη hsm hlen hy q r hr ε d he hd
  obtain ⟨hη₁,hη₂⟩ := le_min_iff.mp hη
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hsm
  rcases le_total ε d with h|h
  · rw [min_eq_left h]
    haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
    have hh := (hcnt w Y t hw hη₁ hs₁ hlen hy ε he q).2 r hr
    refine (measureReal_mono inter_subset_left).trans (hh.trans ?_)
    rw [show C*ε^3 = C*ε*ε^2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
      (sq_nonneg _)
  · rw [min_eq_right h]
    have hh := hstrip w Y t hw hη₂ hs₂ hy q r hr ε he (2*M*d) (by positivity)
    exact (edge_union_count hr.1 hd hM hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
        (sq_nonneg _))

end ColdSheet.Three.Geometry
