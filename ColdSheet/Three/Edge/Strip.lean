/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.ContactCount

/-! Restricting a contact shell to a time strip gains the ratio
of the strip width to the crossing duration of a mollifier. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window}
  {τ t d γ r ρ : ℝ} {p q : E}

lemma strip_cell_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Window) (t M D r ρ d : ℝ),
    0 < M → 0 < D → 0 < ρ → ρ ≤ r → 0 < d → ∀ S : Set (ℝ × E),
    (∀ x ∈ S, ∀ y ∈ S, |x.1-y.1| ≤ d/r) → ∀ g : ℝ × E → ℝ,
    (∀ x ∈ S, |g x| ≤ M*r) →
    (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ ρ → td x.2 y.2 + |(x.1-y.1)*r| ≤ D*ρ) →
    (winMeasure w t).real S ≤ C * (2*M+1) * D^3 * d * ρ^2 := by
  obtain ⟨C,hC,h⟩ := diameter_volume
  refine ⟨C,hC,fun w t M D r ρ d hM hD hρ hr hd S htime g hg hh => ?_⟩
  have hr0 := hρ.trans_le hr
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  have ht (T : Set (ℝ × E)) (hT : T ⊆ S) (hl : ∀ x ∈ T, ∀ y ∈ T, |g x - g y| ≤ ρ) :
      (winMeasure w t).real T ≤ C * (d/r) * (D*ρ)^3 := by
    refine h _ T _ _ (by positivity) (by positivity) fun x hx y hy => ?_
    have hb := hh _ (hT hx) _ (hT hy) (hl _ hx _ hy)
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hb,htime x (hT hx) y (hT hy)⟩
  refine (strip_count hρ hr hM (by positivity) g hg ht).trans_eq ?_
  field_simp

theorem strip_annulus_count (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ q ∈ cube, ∀ r ∈ Ioc (0:ℝ) 1, ∀ ρ ∈ Ioc 0 (δ*r),
      ∀ d : ℝ, 0 < d → ∀ S ⊆ shell Y (w.interval t) q ρ r,
      (∀ x ∈ S, ∀ y ∈ S, |x.1-y.1| ≤ d/r) →
        (winMeasure w t).real S ≤ C * d * ρ^2 := by
  obtain ⟨δ,γ,B,D,hδ,hδ1,hγ,hB,hD,hinv⟩ := cell_inverse hτ hc hi
  obtain ⟨C,hC,hcount⟩ := strip_cell_volume
  obtain ⟨s,hs⟩ := finite_directions hγ
  let K := C * (2*B+1) * D^3
  have hK : 0 < K := by unfold K; positivity
  refine ⟨δ,s.card*K+1,hδ,hδ1,by positivity,?_⟩
  intro w Y t hw hη hsm hy q hq r hr ρ hρ d hd S hS ht
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  let T (a : E) := {x : ℝ × E | x ∈ S ∧ ‖(nearLift q x.2 - q) - r • a‖ ≤ γ*r/2}
  have hsub (x) (hx : x ∈ S) : ∃ a ∈ s, x ∈ T a := by
    obtain ⟨a,ha,h⟩ := hs r hr.1 _ (shell_lift hy (hS hx)).2.2
    exact ⟨a,ha,hx,h⟩
  have hρr := hρ.2.trans (mul_le_of_le_one_left hr.1.le hδ1)
  have hvol (a) (_ : a ∈ s) : (winMeasure w t).real (T a) ≤ K * d * ρ^2 := by
    rcases (T a).eq_empty_or_nonempty with he|⟨z,hz⟩
    · rw [he,measureReal_empty]
      exact mul_nonneg (mul_nonneg hK.le hd.le) (sq_nonneg _)
    obtain ⟨hz₀,hz₁,hz₂⟩ := shell_lift hy (hS hz.1)
    obtain ⟨ℓ,hℓ,hi'⟩ := hinv w Y t hw hη hsm hy q hq r hr ρ hρ.2
      z.1 (hS hz.1).1.1 _ hz₀ hz₁ hz₂
    have hnear (x) (hx : x ∈ T a) : ‖nearLift q x.2 - nearLift q z.2‖ ≤ γ*r := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (nearLift q x.2 - q)
        (r • a) (nearLift q z.2 - q)
      rw [sub_sub_sub_cancel_right,norm_sub_rev (r • a)] at hh
      exact hh.trans ((add_le_add hx.2 hz.2).trans_eq (add_halves _))
    refine hcount w t B D r ρ d hB hD hρ.1 hρr hd (T a)
      (fun x hx y hy' => ht x hx.1 y hy'.1) (fun x => ℓ (nearLift q x.2 - q))
      (fun x hx => axis_measure hB hℓ (shell_lift hy (hS hx.1)).2.2) ?_
    intro x hx y hy' hxy
    rw [← map_sub,sub_sub_sub_cancel_right] at hxy
    have h₁ := shell_lift hy (hS hx.1)
    have h₂ := shell_lift hy (hS hy'.1)
    have h := hi' x.1 (hS hx.1).1.1 y.1 (hS hy'.1).1.1 _ _ (hnear x hx) (hnear y hy') h₁.2.2
      h₂.2.2 h₁.1 h₂.1 hxy
    have hp := td_le_norm_sub (nearLift q x.2) (nearLift q y.2)
    unfold td at hp
    rw [proj_nearLift,proj_nearLift] at hp
    exact (add_le_add_left hp _).trans h
  refine (finite_cover_count s T hsub hvol).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hd.le) (sq_nonneg _)

theorem strip_count_all (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ q, ∀ r ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ∀ d : ℝ, 0 < d → ∀ S ⊆ shell Y (w.interval t) q ρ r,
      (∀ x ∈ S, ∀ y ∈ S, |x.1-y.1| ≤ d/r) →
        (winMeasure w t).real S ≤ C * d * ρ^2 := by
  obtain ⟨δ,C,hδ,_,hC,hcnt⟩ := strip_annulus_count hτ hc hi
  obtain ⟨D,hD,hdiam⟩ := diameter_volume
  refine ⟨δ,max C (8*D/δ^2),hδ,lt_max_of_lt_left hC,?_⟩
  intro w Y t hw hη hsm hy q r hr ρ hρ d hd S hS ht
  rcases le_total ρ (δ*r) with h|h
  · have hs : S ⊆ shell Y (w.interval t) (rep (proj q)) ρ r := by
      intro z hz
      have hz' := hS hz
      have hp := lift_td_eq (hy.2.1.1 z.1 hz'.1.1).1 (proj_rep (proj q))
      unfold shell nearby td at hz' ⊢
      simpa only [mem_setOf_eq,hp,proj_rep] using hz'
    exact (hcnt w Y t hw hη hsm hy _ (rep_mem _) r hr ρ ⟨hρ,h⟩ d hd S hs ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le) (sq_nonneg _))
  have hr' := hr.1
  refine (hdiam (w.interval t) S (2*r) (d/r) (by positivity) (by positivity) ?_).trans ?_
  · intro x hx y hy'
    refine ⟨(td_triangle _ q _).trans ?_,ht x hx y hy'⟩
    rw [td_comm q,two_mul]
    exact add_le_add (hS hx).2.2 (hS hy').2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : 0 ≤ 8*D/δ^2*d))
  exact le_of_eq (by field_simp; ring)

end ColdSheet.Three.Geometry
