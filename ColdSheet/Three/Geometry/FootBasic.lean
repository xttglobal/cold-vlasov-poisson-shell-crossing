/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.CoordinateChart

/-! # Minimising image distance on a transverse torus patch -/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Geometry

variable {Y : Field} {i : Fin 3} {p x o : E} {k c R r M : ℝ}

lemma torus_lower (hl : Lift Y)
    (h : ∀ a b : E, ‖a-o‖ ≤ 3*R → ‖b-o‖ ≤ 3*R → a i = b i →
      c*‖a-b‖ ≤ td (Y a) (Y b)) (a b : E)
    (ha : td a o ≤ R) (hb : td b o ≤ R) (he : a i = b i) :
    c*td a b ≤ td (Y a) (Y b) := by
  obtain ⟨u,hu,hu'⟩ := nearest b o
  let z := wrap (a-b)
  have hz : ‖z‖ = td a b := norm_wrap a b
  have hi : z i = 0 := by
    change (a i-b i)-round (a i-b i) = 0
    simp [he]
  have heq : proj (z+u) = proj a := by
    rw [proj_add,hu,show proj z = proj (a-b) from proj_wrap _,proj_sub,sub_add_cancel]
  have hR := (td_nonneg _ _).trans ha
  have h₂ : ‖z+u-o‖ ≤ 3*R := by
    rw [add_sub_assoc]
    have ht := td_triangle a o b
    rw [td_comm o b] at ht
    exact (norm_add_le _ _).trans (by linarith only [hz,hu',ht,ha,hb])
  have hh := h (z+u) u h₂ (by linarith only [hu',hb,hR])
    (by change z i + u i = u i; rw [hi,zero_add])
  rw [add_sub_cancel_right,hz] at hh
  unfold td at hh
  rwa [lift_td_eq hl heq,lift_td_eq hl hu] at hh

lemma min_patch (hl : Lift Y) (hc : Continuous Y) (a : E) (ha : td (p+eraseCoord i a) o ≤ R)
    (x : E) :
    ∃ b : E, td (p+eraseCoord i b) o ≤ R ∧ ∀ z, td (p+eraseCoord i z) o ≤ R →
      td x (Y (p+eraseCoord i b)) ≤ td x (Y (p+eraseCoord i z)) := by
  let B (v : E) := p + eraseCoord i v
  let S := cube ∩ {v | td (B v) o ≤ R}
  have hB : Continuous B := continuous_const.add (eraseCoord i).continuous
  have hd : Continuous (fun v => td (B v) o) := continuousOn_univ.mp
    (cont_td hB.continuousOn (continuousOn_const (c := o)))
  have hx : Continuous (fun v => td x (Y (B v))) := continuousOn_univ.mp
    (cont_td (continuousOn_const (c := x)) (hc.comp hB).continuousOn)
  have hp (z) : proj (B (rep (proj z))) = proj (B z) := by
    simp only [B,proj_add,eraseCoord_proj i (proj_rep _)]
  have hmem (z) (hz : td (B z) o ≤ R) : rep (proj z) ∈ S := by
    refine ⟨rep_mem _,?_⟩
    change td _ _ ≤ _
    unfold td
    rw [hp]
    exact hz
  have hcomp : IsCompact S := isCompact_cube.inter_right (isClosed_le hd continuous_const)
  obtain ⟨b,hb,hm⟩ := hcomp.exists_isMinOn ⟨_,hmem a ha⟩ hx.continuousOn
  refine ⟨b,hb.2,?_⟩
  intro z hz
  have ht : td x (Y (B b)) ≤ td x (Y (B (rep (proj z)))) := hm (hmem z hz)
  unfold td at ht
  rwa [lift_td_eq hl (hp z)] at ht

lemma close_foot {a b d : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (hk₁ : k ≤ 1/4)
    (hk₂ : k ≤ c/4) (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) (hc' : c*d ≤ a+b) :
    k*(a+d) ≤ b := by
  rw [mul_add]
  linarith only [ha,hab,hc',mul_le_mul_of_nonneg_right hk₁ ha,
    mul_le_mul_of_nonneg_right hk₂ hd]

lemma far_foot {a b d : ℝ} (hM : 0 ≤ M) (hk₁ : k ≤ 1/4) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hr : 4*(M+1)*r ≤ a) (hle : d ≤ 2*r) (hu : a ≤ b + M*d) :
    k*(a+d) ≤ b := by
  have h₁ := mul_le_mul_of_nonneg_left hle hM
  have h₂ := mul_nonneg hM hd
  linarith only [hr,hle,hu,h₁,h₂,ha,hd,mul_le_mul_of_nonneg_right hk₁ (add_nonneg ha hd)]

lemma foot_dist (y z : E) : td (y+z) y = td z 0 ∧ td (y-z) y = td z 0 := by
  constructor
  · rw [← norm_wrap,add_sub_cancel_left,← norm_wrap z,sub_zero]
  · rw [td_comm,← norm_wrap,sub_sub_cancel,← norm_wrap z,sub_zero]

end ColdSheet.Three.Geometry
