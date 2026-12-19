/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Jet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Translation acts by linear isometries. Every smooth periodic field
defines an element of the displacement space. -/
noncomputable section
open Set BoundedContinuousFunction
open scoped Topology ContDiff
namespace ColdSheet.Three.Local

variable {α : ℝ}

def translated (a : E) (u : Jet α) : Jet α := by
  let s : C(E,E) := ⟨fun x => x+a,continuous_id.add continuous_const⟩
  let t : C(Pair,Pair) := ⟨fun p => ⟨p.x+a,p.y+a⟩, continuous_of_discreteTopology⟩
  refine ⟨⟨u.val.1.compContinuous s,u.val.2.1.compContinuous s,u.val.2.2.compContinuous t⟩,
    u.property.1.shift a,fun x => ?_,fun p => ?_⟩
  · change HasFDerivAt (fun y => val u (y+a)) (grad u (x+a)) x
    exact (hasFDerivAt_comp_add_right a).mpr (val_deriv u (x+a))
  · change u.val.2.2 (t p) = (‖p.x-p.y‖ ^ α)⁻¹ • (grad u (p.x+a)-grad u (p.y+a))
    rw [u.property.2.2]
    simp only [quotient,t,ContinuousMap.coe_mk,add_sub_add_right_eq_sub,grad]

theorem translated_apply (a : E) (u : Jet α) (p : E) :
    val (translated a u) p = val u (p+a) := rfl

theorem translated_bound (a : E) (u : Jet α) : ‖translated a u‖ ≤ ‖u‖ := by
  refine ColdSheet.Three.Local.norm_le (norm_nonneg _) (fun p => (u.val.1.norm_coe_le_norm (p+a)).trans
    (le_max_left _ _)) (fun p => norm_grad_le u (p+a)) (fun p => ?_)
  have h : ‖u.val.2.2 ⟨p.x+a,p.y+a⟩‖ ≤ ‖u‖ :=
    (u.val.2.2.norm_coe_le_norm _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [u.property.2.2] at h
  simp only [quotient,add_sub_add_right_eq_sub] at h
  exact h

def translate (a : E) : Jet α →L[ℝ] Jet α :=
  LinearMap.mkContinuous
    { toFun := translated a
      map_add' := fun _ _ => ext_val fun _ => rfl
      map_smul' := fun _ _ => ext_val fun _ => rfl }
    1 (fun u => (translated_bound a u).trans_eq (one_mul _).symm)

theorem translate_apply (a : E) (u : Jet α) (p : E) :
    val (translate a u) p = val u (p+a) := rfl

theorem translate_norm (a : E) (u : Jet α) : ‖translate a u‖ = ‖u‖ := by
  have h : translated (-a) (translated a u) = u := by
    apply ext_val
    intro p
    rw [translated_apply,translated_apply,neg_add_cancel_right]
  have hh := translated_bound (-a) (translated a u)
  rw [h] at hh
  exact le_antisymm (translated_bound a u) hh

theorem translate_zero (u : Jet α) : translate 0 u = u :=
  ext_val fun x => by rw [translate_apply,add_zero]

theorem smooth_lip {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    (hp : Periodic3 f) (hf : ContDiff ℝ ∞ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖f x - f y‖ ≤ M * ‖x-y‖ := by
  obtain ⟨M,hM⟩ := hp.derivative.bounded (hf.continuous_fderiv (by simp))
  exact ⟨M,(norm_nonneg _).trans (hM 0),fun x y =>
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) (fun z _ => hM z) (mem_univ y) (mem_univ x)⟩

theorem smooth_quotient {g : E → Mat} (hα : α ∈ Ioo (0:ℝ) 1) (hp : Periodic3 g)
    (hg : ContDiff ℝ ∞ g) : ∃ M : ℝ, ∀ p, ‖quotient α g p‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := smooth_lip hp hg
  obtain ⟨C,hC⟩ := hp.bounded hg.continuous
  refine ⟨max M (C+C),fun p => ?_⟩
  rw [quotient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases le_total ‖p.x-p.y‖ 1 with h|h
  · apply le_trans _ (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left (hb _ _) (by positivity)).trans ?_
    rw [mul_left_comm,← div_eq_inv_mul]
    apply mul_le_of_le_one_right hM
    exact div_le_one_of_le₀ (Real.self_le_rpow_of_le_one (norm_nonneg _) h hα.2.le)
      (by positivity)
  · apply le_trans _ (le_max_right _ _)
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _)))
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h hα.1.le)

theorem mem_jet {f : Field} (hα : α ∈ Ioo (0:ℝ) 1) (hp : Periodic3 f)
    (hf : ContDiff ℝ ∞ f) : ∃ u : Jet α, val u = f := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨A,hA⟩ := hp.bounded hf.continuous
  obtain ⟨B,hB⟩ := hp.derivative.bounded hd.continuous
  obtain ⟨C,hC⟩ := smooth_quotient hα hp.derivative hd
  exact ⟨⟨⟨ofNormedAddCommGroup f hf.continuous A hA,
    ofNormedAddCommGroup _ hd.continuous B hB,
    ofNormedAddCommGroupDiscrete _ C hC⟩,hp,
    fun x => (hf.differentiable (by simp) x).hasFDerivAt,fun _ => rfl⟩,rfl⟩

end ColdSheet.Three.Local
