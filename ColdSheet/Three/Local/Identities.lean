/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Operator
import ColdSheet.Three.Local.Force

/-! The div–curl system characterizes the physical acceleration at smooth
labels. The polynomial system commutes with translations on the entire
Hölder space, including labels which have just one derivative. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Matrix ContDiff
namespace ColdSheet.Three.Local

variable {α : ℝ} {Γ K} {R : Inverse α}

lemma matrix_identity {A B H : Fits.Mat3} (ha : A.det ≠ 0)
    (hs : Hᵀ = H) (ht : H.trace = 1 / A.det - 1) (hb : B = -(H * A)) (i j : Index) :
    let N := B * (1 - A.adjugate)
    (if i = j then A.det - 1 + N.trace else 0) + (N i j - N j i) =
      (if i = j then B.trace else 0) + (B i j - B j i) := by
  have h : B * A.adjugate = -(A.det • H) := by
    rw [hb,neg_mul,mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
  have he : B * (1 - A.adjugate) = B + A.det • H := by
    rw [mul_sub,mul_one,h,sub_neg_eq_add]
  have hSym : H j i = H i j := congrArg (fun C : Fits.Mat3 => C i j) hs
  have htr : A.det - 1 + (B + A.det • H).trace = B.trace := by
    rw [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,ht,mul_sub,
      mul_div_cancel₀ _ ha,mul_one]
    ring
  dsimp only
  rw [he,htr,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,hSym,
    add_sub_add_right_eq_sub]

lemma physical_data (hg : IsGreen Γ K) (ha : 0 < α) (x g : Jet α)
    (hs : ContDiff ℝ ∞ (positions x)) (hj : ∀ p, 0 < jacAt x p)
    (he : val g = F K (positions x)) :
    totalData ha x g = divCurl (deformation ha g) := by
  have hp (p) : 0 < (fderiv ℝ (positions x) p).toLinearMap.det := by
    rw [(positions_deriv _ _).fderiv]
    exact hj p
  funext i j
  apply read_ext
  intro p
  obtain ⟨H,hH,ht,hB⟩ := tidalIdentity hg _ (positions_lift x) hs hp p
  have hd : (jacMat x p).det = (fderiv ℝ (positions x) p).toLinearMap.det := by
    rw [jacMat,coords_det,(positions_deriv _ _).fderiv]
  have hbg : coords (grad g p) = -(H * jacMat x p) := by
    rw [← (val_deriv g p).fderiv,he,hB,(positions_deriv x p).fderiv]
    rfl
  rw [data_read]
  refine (matrix_identity (A := jacMat x p) (B := coords (grad g p)) (H := H)
    (by rw [hd]; exact (hp p).ne') hH (by rw [hd]; exact ht) hbg i j).trans ?_
  have hadd (a b : Scalar α) : read (a+b) p = read a p + read b p := rfl
  have hsub (a b : Scalar α) : read (a-b) p = read a p - read b p := rfl
  have hzero : read (0 : Scalar α) p = 0 := rfl
  by_cases h : i = j <;> simp only [h,divCurl,deformation,if_true,if_false,hadd,hsub,
    hzero,read_sum,read_entry,Matrix.trace,Matrix.diag_apply]

theorem physical_fixed (hg : IsGreen Γ K) (hR : Realizes K R) (ha : α ∈ Ioo (0:ℝ) 1)
    (x : Jet α) (hx : x ∈ good α) (hs : ContDiff ℝ ∞ (positions x)) :
    (∀ q, Absolute K (positions x) q) ∧ ∃ g : Jet α, val g = F K (positions x) ∧
      source R ha.1 x + errorOp R ha.1 x g = g := by
  obtain ⟨j,hj,h⟩ := hx
  have hdet (p) : j ≤ jac (positions x) p := by
    rw [jac,(positions_deriv x p).fderiv]
    exact h p
  obtain ⟨habs,hmean⟩ := force_integral hg (positions_lift x) hs hj hdet
  have hf := force_smooth hg (positions_lift x) hs (fun p => hj.trans_le (hdet p))
  obtain ⟨g,he⟩ := mem_jet ha (Density.force_periodic hg.2.1 (positions_lift x)) hf
  refine ⟨habs,g,he,?_⟩
  rw [fixed_sum,physical_data hg ha.1 x g hs (fun p => hj.trans_le (h p)) he]
  exact hodge hg hR ha.1 g (by rwa [he]) (by rwa [he])

theorem translate_sum (hR : Realizes K R) (ha : 0 < α) (x g : Jet α) (a : E) :
    translate a (source R ha x + errorOp R ha x g) =
      source R ha (translate a x) + errorOp R ha (translate a x) (translate a g) := by
  have he (i j p) :
      read (totalData ha (translate a x) (translate a g) i j) p = read (totalData ha x g i j) (p+a) := by
    rw [data_read,data_read]
    rfl
  have h (i j) : translate a (R i j (totalData ha x g i j)) =
      R i j (totalData ha (translate a x) (translate a g) i j) := by
    refine ext_val fun p => ?_
    rw [translate_apply,hR,hR]
    have hh : convolution K (read (totalData ha x g i j)) (p+a) =
        convolution K (read (totalData ha (translate a x) (translate a g) i j)) p := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [he,add_sub_right_comm]
    rw [hh]
  simp only [fixed_sum,reconstruct,map_neg,map_sum,h]

end ColdSheet.Three.Local
