/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Scalar

/-! Extract matrix entries from a displacement jet. -/
noncomputable section
open Set BoundedContinuousFunction
open scoped BoundedContinuousFunction
namespace ColdSheet.Three.Local
variable {α : ℝ}

lemma grad_periodic (u : Jet α) : Periodic3 (grad u) := by
  intro p q h
  rw [← (val_deriv u p).fderiv,← (val_deriv u q).fderiv,(val_periodic u).derivative _ _ h]

lemma grad_holder (u : Jet α) (ha : 0 < α) : HolderBound (grad u) α ‖u‖ := by
  intro p q
  obtain ⟨z,hz,he⟩ := Geometry.nearest p q
  rw [← grad_periodic u _ _ hz,← he]
  by_cases h : z = q
  · rw [h,sub_self,norm_zero]
    positivity
  have hb : ‖u.val.2.2 ⟨z,q⟩‖ ≤ ‖u‖ := (u.val.2.2.norm_coe_le_norm _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hp := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr h) α
  rw [u.property.2.2,quotient,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_le_iff₀ hp,mul_comm] at hb
  exact hb

lemma entry_bound (L : Mat) (i j : Fin 3) : ‖L (axes j) i‖ ≤ ‖L‖ :=
  (PiLp.norm_apply_le _ _).trans ((L.le_opNorm _).trans_eq (by rw [axes.norm_eq_one,mul_one]))

lemma entry_mem (ha : 0 < α) (i j : Fin 3) (u : Jet α) :
    ∃ a : Scalar α, read a = (fun p => grad u p (axes j) i) ∧ ‖a‖ ≤ ‖u‖ := by
  refine scalar_mem (norm_nonneg _) (fun x y h => ?_) ?_
    (fun p => (entry_bound _ _ _).trans (norm_grad_le u p)) (fun p q => ?_)
  · rw [grad_periodic u x y h]
  · exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
      (u.val.2.1.continuous.clm_apply continuous_const)
  · exact (entry_bound (grad u p - grad u q) i j).trans (grad_holder u ha p q)

def entry (ha : 0 < α) (i j : Fin 3) : Jet α →L[ℝ] Scalar α := by
  let f := fun u : Jet α => (entry_mem ha i j u).choose
  have he (u) : read (f u) = fun p => grad u p (axes j) i := (entry_mem ha i j u).choose_spec.1
  refine LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v => read_ext fun p => ?_
      map_smul' := fun c u => read_ext fun p => ?_ }
    1 (fun u => by rw [one_mul]; exact (entry_mem ha i j u).choose_spec.2)
  · change read (f (u+v)) p = read (f u) p + read (f v) p
    rw [he,he,he]
    rfl
  · change read (f (c • u)) p = c • read (f u) p
    rw [he,he]
    rfl

lemma read_entry (ha : 0 < α) (i j : Fin 3) (u : Jet α) (p : E) :
    read (entry ha i j u) p = coords (grad u p) i j := by
  rw [coords_apply]
  exact congrFun (entry_mem ha i j u).choose_spec.1 _

lemma jet_mem {f : Field} {B : ℝ} (ha : 0 < α) (hB : 0 ≤ B) (hp : Periodic3 f)
    (hd : Differentiable ℝ f) (hv : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖fderiv ℝ f x‖ ≤ B)
    (hh : HolderBound (fderiv ℝ f) α B) : ∃ u : Jet α, val u = f ∧ ‖u‖ ≤ B := by
  let g := fderiv ℝ f
  have hb (p q) : ‖g p - g q‖ ≤ B * ‖p-q‖ ^ α := (hh p q).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (td_nonneg _ _) (td_le_norm_sub _ _) ha.le) hB)
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => hb q p) ?_
    have h : Continuous (fun q : E => B * ‖q-p‖ ^ α) := by have := ha.le; fun_prop
    simpa [Real.zero_rpow ha.ne'] using h.tendsto p
  have hq (p : Pair) : ‖quotient α g p‖ ≤ B := by
    rw [quotient,norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
    exact div_le_of_le_mul₀ (by positivity) hB (hb p.x p.y)
  let u : Jet α :=
    ⟨⟨ofNormedAddCommGroup f hd.continuous B hv, ofNormedAddCommGroup g hc B hg,
      ofNormedAddCommGroupDiscrete _ B hq⟩,hp,fun p => (hd p).hasFDerivAt,fun _ => rfl⟩
  exact ⟨u,rfl,Local.norm_le hB hv hg hq⟩

end ColdSheet.Three.Local
