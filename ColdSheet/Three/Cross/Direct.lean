/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Union
import ColdSheet.Three.Cross.Shell
import ColdSheet.Three.Cross.DirectResult

/-! Direct comparison of mollifiers on all shells where their
derivative gain compensates the change of the Hölder power. -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {χ φ : Potential} {X : Sheet} {τ : ℝ}

theorem direct_shift (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    DirectEstimate K χ X τ := by
  obtain ⟨δ₁,R,hδ₁,hR,hrec⟩ := recover_uniform hτ hc hi
  obtain ⟨δ₂,D,hδ₂,hD,hcnt⟩ := source_count hτ hc hi
  obtain ⟨H,hH,hLip⟩ := class_lip hτ hc hi
  obtain ⟨A,hA,hb⟩ := bump_lip hχ
  obtain ⟨_,_,hbump⟩ := bump_bound hχ
  let L := 1+8*H
  have hL : 0 < L := by unfold L; positivity
  let C := shellTotal * (D*L^3) * (8*A*H*R)
  have hT := shellTotal_pos
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨min (min δ₁ 1) δ₂,C+1,by positivity,by positivity,?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen ha hε h p q d hd W hcont hW hs
  obtain ⟨hsm₁,hsm₂⟩ := le_min_iff.mp hsm
  have hy := h.2.2.2.2.1
  have hB := h.2.2.1
  have hP := powerWeight_nonneg w t f hd.le
  have hd1 := td_le_one p q
  have he := hε.1
  have hr := hrec w Y t hw (le_min_iff.mp hsm₁).1 hy
  have hj (s) (hs : s ∈ w.interval t) (u) := ((hr s hs).1 u).1
  have hli := hLip w Y t hw (le_min_iff.mp hsm₁).2 hy
  have hcount := (hcnt w Y t hw (le_min_iff.mp hη).2 hsm₂ hlen hy
    (L*ε) (mul_pos hL he) p).2
  let g (z : ℝ × E) := W z.2 • shiftTerm χ ε Y U f p q z
  have hg : Integrable g (winMeasure w t) := by
    refine (shift_integrable hχ hε h hj p q).bdd_smul 1
      (hcont.comp continuous_snd).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hW _).1]
    exact (hW _).2
  haveI : IsFiniteMeasure (winMeasure w t) := by unfold winMeasure Window.interval; infer_instance
  refine (norm_integral_le_integral_norm g).trans ((decay_sum ⟨hd,hd1⟩ he
    (by positivity : 0 ≤ D*L^3) (by positivity : 0 ≤ 8*A*H*R*B*powerWeight w t f d)
    hg.norm (source_dist_cont p).measurable (fun z => td_le_one _ _) ?_ ?_).trans ?_)
  · filter_upwards [win_ae w t] with z hz hn
    exact direct_norm h hd ha he hH hA.le hR.le hz (hW _) (hs _)
      (hli _ hz p q) (hb ε hε) ((hr _ hz).1 _).2 hn
  · intro r hr'
    refine ⟨shell Y (w.interval t) p (L*ε) r,(hcount r hr').trans_eq (by ring),?_⟩
    filter_upwards [win_ae w t] with z hz hd' hn
    exact ⟨direct_nearby hd he hH hz (hs _) (hli _ hz p q)
      (fun x y => (hbump ε he x y).2) hn,hd'⟩
  · refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one : C ≤ C+1) hB)
      (weight_le_Λ w t f hd.le hd1) hP (by positivity))
    unfold C
    exact le_of_eq (by ring)

end ColdSheet.Three.Geometry
