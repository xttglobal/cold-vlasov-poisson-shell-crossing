/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Identities
import ColdSheet.Three.Before.Compact

/-! Relabel the reference state by its current spatial position. -/
noncomputable section
open Set MeasureTheory
open scoped Matrix ContDiff
namespace ColdSheet.Three.Local

variable {α : ℝ} {Γ K} {Y : Field} {R : Inverse α}

lemma relabel_matrix {A B W H H₀ : Fits.Mat3} {J : ℝ} (ha : A.det ≠ 0) (hj : J ≠ 0)
    (hs : Hᵀ = H) (ht : H.trace = 1 / (A.det * J) - 1) (hb : B = -(H * A))
    (hs₀ : H₀ᵀ = H₀) (ht₀ : H₀.trace = 1 / J - 1) (hw : W = -H₀) (i j : Index) :
    let N := B * (1 - A.adjugate)
    (if i = j then A.det - 1 + N.trace else 0) + (N i j - N j i) =
      (if i = j then (B-W).trace else 0) + ((B-W) i j - (B-W) j i) := by
  have h : B * A.adjugate = -(A.det • H) := by
    rw [hb,neg_mul,mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
  have he : B * (1 - A.adjugate) = B + A.det • H := by
    rw [mul_sub,mul_one,h,sub_neg_eq_add]
  have hSym : H j i = H i j := congrArg (fun C : Fits.Mat3 => C i j) hs
  have hSym₀ : H₀ j i = H₀ i j := congrArg (fun C : Fits.Mat3 => C i j) hs₀
  have htr : A.det - 1 + (B + A.det • H).trace = (B-W).trace := by
    rw [hw,sub_neg_eq_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,ht,ht₀]
    field_simp
    ring
  dsimp only
  rw [he,htr,hw,sub_neg_eq_add]
  simp only [Matrix.add_apply,Matrix.smul_apply,hSym,hSym₀,add_sub_add_right_eq_sub]

lemma relabel_coords {x : Jet α} (hs : ContDiff ℝ ∞ (positions x)) (hc : ContDiff ℝ ∞ Y) (q : E) :
    coords (fderiv ℝ (positions x ∘ Y) q) = jacMat x (Y q) * coords (fderiv ℝ Y q) := by
  rw [fderiv_comp q (hs.differentiable (by simp) _) (hc.differentiable (by simp) _),
    coords_comp,(positions_deriv _ _).fderiv]
  rfl

lemma relabel_jac {x : Jet α} (hs : ContDiff ℝ ∞ (positions x)) (hc : ContDiff ℝ ∞ Y) (q : E) :
    jac (positions x ∘ Y) q = jacAt x (Y q) * jac Y q := by
  rw [jac,← coords_det,relabel_coords hs hc,Matrix.det_mul,jacMat,coords_det,coords_det]
  rfl

lemma relabel_lift (hy : Lift Y) (x : Jet α) : Lift (positions x ∘ Y) := by
  intro a b h
  change Y a + val x (Y a) - a = Y b + val x (Y b) - b
  rw [val_periodic x _ _ (hy.proj_eq h),add_sub_right_comm,add_sub_right_comm (Y b)]
  exact congrArg (· + val x (Y b)) (hy a b h)

lemma relabel_data (hg : IsGreen Γ K) (ha : 0 < α) (x g w : Jet α)
    (hy : Lift Y) (hc : ContDiff ℝ ∞ Y) (hj : ∀ q, 0 < jac Y q)
    (hs : ContDiff ℝ ∞ (positions x)) (hp : ∀ p, 0 < jacAt x p)
    (hw : val w ∘ Y = F K Y) (c : E)
    (he : val g ∘ Y = fun q => F K (positions x ∘ Y) q - c) :
    totalData ha x g = divCurl (deformation ha (g-w)) := by
  let Z := positions x ∘ Y
  have hZ : ContDiff ℝ ∞ Z := hs.comp hc
  have hJ (q) : 0 < jac Z q := (relabel_jac hs hc q).symm ▸ mul_pos (hp _) (hj q)
  funext i j
  apply read_ext
  intro p
  obtain ⟨q,rfl⟩ := (hy.bijective hc hj).2 p
  obtain ⟨H,hH,ht,hB⟩ := tidalIdentity hg _ (relabel_lift hy x) hZ hJ q
  obtain ⟨H₀,hH₀,ht₀,hW⟩ := tidalIdentity hg _ hy hc hj q
  have hdet : (jacMat x (Y q)).det = jacAt x (Y q) := coords_det _
  have hinv : IsUnit (coords (fderiv ℝ Y q)) := by
    rw [Matrix.isUnit_iff_isUnit_det,coords_det]
    exact isUnit_iff_ne_zero.mpr (hj q).ne'
  have hg' : coords (grad g (Y q)) = -(H * jacMat x (Y q)) := by
    apply hinv.mul_right_cancel
    have hd := ((val_deriv g (Y q)).comp q (hc.differentiable (by simp) q).hasFDerivAt).fderiv
    rw [← coords_comp,← hd,he, fderiv_sub_const, hB, relabel_coords hs hc, ← mul_assoc, neg_mul]
  have hw' : coords (grad w (Y q)) = -H₀ := by
    apply hinv.mul_right_cancel
    have hd := ((val_deriv w (Y q)).comp q (hc.differentiable (by simp) q).hasFDerivAt).fderiv
    rw [← coords_comp,← hd,hw,hW,neg_mul]
  have ht' : H.trace = 1 / ((jacMat x (Y q)).det * jac Y q) - 1 := by
    rw [hdet,← relabel_jac hs hc]
    exact ht
  rw [data_read]
  refine (relabel_matrix (A := jacMat x (Y q)) (B := coords (grad g (Y q)))
    (W := coords (grad w (Y q))) (H := H) (H₀ := H₀) (J := jac Y q)
    (by rw [hdet]; exact (hp _).ne') (hj q).ne' hH ht' hg' hH₀ ht₀ hw' i j).trans ?_
  have hadd (a b : Scalar α) : read (a+b) (Y q) = read a (Y q) + read b (Y q) := rfl
  have hsub (a b : Scalar α) : read (a-b) (Y q) = read a (Y q) - read b (Y q) := rfl
  have hzero : read (0 : Scalar α) (Y q) = 0 := rfl
  have hcoords : coords (grad (g-w) (Y q)) = coords (grad g (Y q)) - coords (grad w (Y q)) := by
    ext i j
    simp only [Matrix.sub_apply,coords_apply]
    rfl
  by_cases h : i = j <;> simp only [h,divCurl,deformation,if_true,if_false,hadd,hsub,
    hzero,read_sum,read_entry,hcoords,Matrix.trace,Matrix.diag_apply]

end ColdSheet.Three.Local
