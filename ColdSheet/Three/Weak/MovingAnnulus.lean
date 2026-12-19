/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.MovingCell

/-! # Annular tube volume at a moving observer -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Weak
open Geometry

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

theorem moving_annulus (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      MapClass X Y w t → ∀ q ∈ cube, ∀ R ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc 0 (δ*R),
      ∀ b ∈ Ioc 0 u, ∀ P : ℝ → E, Continuous P → ∀ S : Set (ℝ × E),
      (∀ z ∈ S, z ∈ Geometry.shell Y (w.interval t) q u R ∧ td (P z.1) (Y.x z.1 z.2) ≤ b) →
      (let V := ((volume.restrict (w.interval t)).prod dq).real S
       V ≤ C*u*b^2 ∧
       ((∀ x ∈ S, ∀ y ∈ S, ‖(P x.1-Y.x x.1 q)-(P y.1-Y.x y.1 q)‖ ≤
           δ*R*|x.1-y.1|) → V ≤ C*b^3)) := by
  obtain ⟨δ,γ,B,D,hδ,hδ1,hγ,hB,hD,hinv⟩ := moving_inverse hτ hc hi
  obtain ⟨ε,A,hε,hA,hs⟩ := spatial_count hτ hc hi
  obtain ⟨C,hC,hcount⟩ := cell_count
  obtain ⟨F,hF⟩ := finite_directions hγ
  let d := min δ (min ε (2*D)⁻¹)
  have hd : 0 < d := by unfold d; positivity
  have hdδ : d ≤ δ := min_le_left _ _
  have hdε : d ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hdD : d ≤ (2*D)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  let K := max (2*A*(2*B+1)*D^2) (C*(2*B+1)*(2*D)^4)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨d,F.card*K+1,hd,hdδ.trans hδ1,by positivity,?_⟩
  intro w Y t hw hη hsm hy q hq R hR u hu b hb P hP S hS
  have hspace := hs w Y t hw (hη.trans hdε) (hsm.trans hdε) hy
  haveI : IsFiniteMeasure (volume.restrict (w.interval t)) := by unfold Window.interval; infer_instance
  let T := fun a => {x | x ∈ S ∧ ‖(nearLift q x.2 - q) - R • a‖ ≤ γ*R/2}
  have hsub (x) (hx : x ∈ S) : ∃ a ∈ F, x ∈ T a := by
    obtain ⟨a,ha,h⟩ := hF R hR.1 _ (shell_lift hy (hS x hx).1).2.2
    exact ⟨a,ha,hx,h⟩
  have hu' := hu.2.trans (mul_le_mul_of_nonneg_right hdδ hR.1.le)
  have huR := hu'.trans (mul_le_of_le_one_left hR.1.le hδ1)
  let slow := ∀ x ∈ S, ∀ y ∈ S, ‖(P x.1-Y.x x.1 q)-(P y.1-Y.x y.1 q)‖ ≤ d*R*|x.1-y.1|
  let ν := (volume.restrict (w.interval t)).prod dq
  have ht (a) (_ : a ∈ F) : ν.real (T a) ≤ K*u*b^2 ∧ (slow → ν.real (T a) ≤ K*b^3) := by
    rcases (T a).eq_empty_or_nonempty with he|⟨z,hz⟩
    · rw [he,measureReal_empty]
      have := hu.1
      have := hb.1
      exact ⟨by positivity,fun _ => by positivity⟩
    have hl (x) (hx : x ∈ T a) := shell_lift hy (hS x hx.1).1
    obtain ⟨hz₀,hz₁,hz₂⟩ := hl z hz
    obtain ⟨ℓ,hℓ,hi'⟩ := hinv w Y t hw (hη.trans hdδ) (hsm.trans hdδ)
      hy q hq R hR u hu' z.1 (hS z hz.1).1.1.1 _ hz₀ hz₁ hz₂
    have hnear (x) (hx : x ∈ T a) : ‖nearLift q x.2 - nearLift q z.2‖ ≤ γ*R := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (nearLift q x.2 - q)
        (R • a) (nearLift q z.2 - q)
      rw [sub_sub_sub_cancel_right,norm_sub_rev (R • a)] at hh
      exact hh.trans ((add_le_add hx.2 hz.2).trans_eq (add_halves _))
    let g := fun x : ℝ × E => ℓ (nearLift q x.2 - q)
    have hg (x) (hx : x ∈ T a) : |g x| ≤ B*R := axis_measure hB hℓ (hl x hx).2.2
    have hs' (x) (hx : x ∈ T a) := (hS x hx.1).1.1.1
    have hdist (x) (hx : x ∈ T a) : td (Y.x x.1 (nearLift q x.2)) (P x.1) ≤ b := by
      unfold td
      rw [lift_td_eq (hy.2.1.1 _ (hs' x hx)).1 (proj_nearLift _ _)]
      exact (td_comm _ _).le.trans (hS x hx.1).2
    have hpair (x) (hx : x ∈ T a) (y) (hy' : y ∈ T a) (Q Q' : E) (e : ℝ)
        (hx' : td (Y.x x.1 (nearLift q x.2)) Q ≤ e)
        (hy'' : td (Y.x y.1 (nearLift q y.2)) Q' ≤ e)
        (hxy : |g x-g y| ≤ e) :
        td x.2 y.2 + |(x.1-y.1)*R| ≤ D*(e + ‖(Q-Y.x x.1 q)-(Q'-Y.x y.1 q)‖) := by
      unfold g at hxy
      rw [← map_sub,sub_sub_sub_cancel_right] at hxy
      have h₁ := hl x hx
      have h₂ := hl y hy'
      have h := hi' x.1 (hs' x hx) y.1 (hs' y hy') _ _ (hnear x hx) (hnear y hy') h₁.2.2
        h₂.2.2 h₁.1 h₂.1 Q Q' e hx' hy'' hxy
      have htd := td_le_norm_sub (nearLift q x.2) (nearLift q y.2)
      unfold td at htd
      rw [proj_nearLift,proj_nearLift] at htd
      exact (add_le_add_left htd _).trans h
    constructor
    · refine le_trans (moving_cell hy hP hA hspace hB hD hu.1 huR hb.1
        (fun x hx => ⟨hs' x hx,(hS x hx.1).2⟩) hg ?_)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1.le) (sq_nonneg _))
      intro x hx y hy' hxy
      simpa only [sub_self,norm_zero,add_zero] using
        hpair x hx y hy' _ _ u (hl _ hx).1 (hl _ hy').1 hxy
    · intro hslow
      refine le_trans (hcount w t B (2*D) R b hB (by positivity) hb.1 (hb.2.trans huR)
        (T a) g hg ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hb.1.le _))
      intro x hx y hy' hxy
      have h := hpair x hx y hy' _ _ b (hdist _ hx) (hdist _ hy') hxy
      apply moving_absorb hD (td_nonneg _ _) (abs_nonneg _) _ h
      rw [abs_mul,abs_of_pos hR.1]
      exact (hslow x hx.1 y hy'.1).trans (by
        rw [mul_assoc,mul_comm R]
        exact mul_le_mul_of_nonneg_right hdD (by have := hR.1; positivity))
  have hsum (v : ℝ) (hv : 0 ≤ v) (hh : ∀ a ∈ F, ν.real (T a) ≤ K*v) :
      ν.real S ≤ (F.card*K+1)*v := by
    refine (finite_cover_count F T hsub hh).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hv
  constructor
  · rw [mul_assoc (F.card*K+1)]
    refine hsum _ (mul_nonneg hu.1.le (sq_nonneg _)) fun a ha => ?_
    rw [← mul_assoc]
    exact (ht a ha).1
  exact fun h => hsum _ (pow_nonneg hb.1.le _) (fun a ha => (ht a ha).2 h)

end ColdSheet.Three.Weak
