/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.FootBasic
import ColdSheet.Three.Geometry.TangentEstimate

/-! # A common foot for opposite translations

Minimise on the larger patch if the image approaches the target.
Otherwise use any point on the smaller patch and the global Lipschitz bound.
-/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Geometry
variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}
variable {i : Fin 3} {o : E} {k c R r M : ℝ}

lemma foot (F : Field) (hl : Lift F) (hc : Continuous F)
    (hM : 0 ≤ M) (hLip : ∀ u v, td (F u) (F v) ≤ M * td u v)
    (hc₀ : 0 < c) (hlo : ∀ a b : E, td a o ≤ R → td b o ≤ R → a i = b i →
      c * td a b ≤ td (F a) (F b))
    (hk : 0 ≤ k) (hkr : k ≤ 1/4) (hkc : k ≤ c/4) (hr : 0 < r)
    (hr' : (16*(M+1)+3*c)*r ≤ c*R) (x p : E) :
    ∃ a : E, let P := eraseCoord i
             let y := p+P a
             ∀ z, td (y+P z) o ≤ r ∨ td (y-P z) o ≤ r →
              k*(td x (F y)+td (P z) 0) ≤ td x (F (y+P z)) ∧
              k*(td x (F y)+td (P z) 0) ≤ td x (F (y-P z)) := by
  let P := eraseCoord i
  let Z (a : E) := p + P a
  let D (a : E) := td (Z a) o
  let g (a : E) := td x (F (Z a))
  have he (a) : Z a i = p i := by
    change p i + eraseCoord i a i = p i
    simp [eraseCoord_apply]
  have ep (b z) : Z (b+z) = Z b + P z := by simp only [Z,map_add,add_assoc]
  have em (b z) : Z (b-z) = Z b - P z := by simp only [Z,map_sub,add_sub_assoc]
  have hrR : r ≤ R := by
    apply le_of_mul_le_mul_left _ hc₀
    linarith only [hr',hr,mul_nonneg hM hr.le,mul_pos hc₀ hr]
  have slope (a b) (ha : D a ≤ R) (hb : D b ≤ R) :
      c * td (Z a) (Z b) ≤ g a + g b := by
    apply (hlo _ _ ha hb ((he a).trans (he b).symm)).trans
    have hh := td_triangle (F (Z a)) x (F (Z b))
    rw [td_comm _ x] at hh
    exact hh
  have hchoose : ∃ b : E, (∃ a, D a ≤ r) → ∀ u, td (Z u) (Z b) ≤ r+D b →
      k * (g b + td (Z u) (Z b)) ≤ g u := by
    by_cases ha : ∃ a, D a ≤ r ∧ g a ≤ 4*(M+1)*r
    · obtain ⟨a,ha,hga⟩ := ha
      have haR := ha.trans hrR
      obtain ⟨b,hb,hm⟩ := min_patch hl hc (i:=i) (p:=p) (o:=o) a haR x
      have hgb : g b ≤ 4*(M+1)*r := (hm a haR).trans hga
      have hb' : r+2*D b ≤ R := by
        have ht : D b ≤ td (Z b) (Z a) + D a := td_triangle _ _ _
        apply le_of_mul_le_mul_left _ hc₀
        linarith only [hgb,hga,slope b a hb haR,hr',mul_le_mul_of_nonneg_left ht hc₀.le,
          mul_le_mul_of_nonneg_left ha hc₀.le]
      refine ⟨b,fun _ u hu => ?_⟩
      have hu' : D u ≤ R := (td_triangle (Z u) (Z b) o).trans
        (show td (Z u) (Z b) + D b ≤ R by linarith only [hu,hb'])
      apply close_foot hc₀ hk hkr hkc (td_nonneg _ _) (td_nonneg _ _) (hm u hu')
      rw [add_comm]
      exact slope u b hu' hb
    · by_cases hb : ∃ a, D a ≤ r
      · obtain ⟨b,hb⟩ := hb
        have hgb : 4*(M+1)*r ≤ g b := le_of_not_ge (fun hh => ha ⟨b,hb,hh⟩)
        refine ⟨b,fun _ u hu => ?_⟩
        apply far_foot hM hkr (td_nonneg _ _) (td_nonneg _ _) hgb (by linarith only [hu,hb])
        exact (td_triangle x (F (Z u)) (F (Z b))).trans
          (add_le_add le_rfl (hLip _ _))
      · exact ⟨0,fun h => False.elim (hb h)⟩
  obtain ⟨b,hh⟩ := hchoose
  refine ⟨b,?_⟩
  dsimp only
  intro z hz
  change td (Z b + P z) o ≤ r ∨ td (Z b - P z) o ≤ r at hz
  rw [← ep,← em] at hz
  have ha : ∃ a, D a ≤ r := hz.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have h₁ : td (Z (b+z)) (Z b) = td (P z) 0 := by rw [ep]; exact (foot_dist _ _).1
  have h₂ : td (Z (b-z)) (Z b) = td (P z) 0 := by rw [em]; exact (foot_dist _ _).2
  have hv : td (P z) 0 ≤ r + D b := by
    have hm (u : E) (hu : td (Z u) o ≤ r) (he' : td (Z u) (Z b) = td (P z) 0) :=
      he'.symm.le.trans ((td_triangle (Z u) o (Z b)).trans (add_le_add hu (td_comm o (Z b)).le))
    exact hz.elim (fun h => hm _ h h₁) (fun h => hm _ h h₂)
  have hp := hh ha (b+z) (h₁.le.trans hv)
  have hm := hh ha (b-z) (h₂.le.trans hv)
  rw [h₁] at hp
  rw [h₂] at hm
  change k * (g b + td (P z) 0) ≤ td x (F (Z b + P z)) ∧
         k * (g b + td (P z) 0) ≤ td x (F (Z b - P z))
  rw [← ep,← em]
  exact ⟨hp,hm⟩

theorem local_slice (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (p₀ : E) : ∃ (i : Fin 3) (k r δ : ℝ), k ∈ Ioc (0:ℝ) 1 ∧ 0<r ∧ 0<δ ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ=τ → w.C₀*w.h ≤δ → MapClass X Y w t →
      ∀ s∈w.interval t, ∀ (x p:E), ∃ a:E, let P := eraseCoord i
        let y := p+P a
        ∀ z, td (y+P z) p₀ ≤ r ∨ td (y-P z) p₀ ≤ r →
         k*(td x (Y.x s y)+td (P z) 0) ≤ td x (Y.x s (y+P z)) ∧
         k*(td x (Y.x s y)+td (P z) 0) ≤ td x (Y.x s (y-P z)) := by
  obtain ⟨i,c,R₀,δ,hc₀,hR₀,hδ,hlo⟩ := coordinate_chart hτ hc hi p₀
  obtain ⟨M,hM,hgrad⟩ := class_gradient hτ hc hi
  let R := R₀/3
  let k := min (1/4) (c/4)
  let B := 16*(M+1)+3*c
  let r := c*R/B
  have hR : 0 < R := by unfold R; positivity
  have hB : 0 < B := by unfold B; positivity
  have hk : 0 < k := by unfold k; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨i,k,r,min δ 1,⟨hk,(min_le_left _ _).trans (by norm_num)⟩,hr,by positivity,?_⟩
  intro w Y t hw hsmall hy s hs x p
  have hl := (hy.2.1.1 s hs).1
  have hg := (hgrad w Y t hw (hsmall.trans (min_le_right _ _)) hy s hs).2
  refine foot _ hl (hy.2.1.2.1 s hs).continuous hM hg hc₀ (R:=R)
    (torus_lower hl ?_) hk.le (min_le_left _ _) (min_le_right _ _) hr
    (mul_div_cancel₀ _ hB.ne').le x p
  intro a b ha hb he
  rw [show 3*R = R₀ by unfold R; ring] at ha hb
  exact hlo w Y t hw (hsmall.trans (min_le_left _ _)) hy s hs a b ha hb he

end ColdSheet.Three.Geometry
