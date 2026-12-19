/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Hodge
import ColdSheet.Three.Local.Polynomial

/-! Assemble the div–curl equation. With A = I + Du, the unknown derivative
Dg differs from Dg adj(A) by Dg (I - adj(A)), a small bounded operator. -/
noncomputable section
open Set
open scoped Matrix ContDiff
namespace ColdSheet.Three.Local

variable {α : ℝ}

def readAt (α : ℝ) (p : E) : Scalar α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun r => read r p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun r => by rw [one_mul]; exact read_norm r p)

lemma read_sum {ι : Type} [Fintype ι] (f : ι → Scalar α) (p : E) :
    read (∑ i, f i) p = ∑ i, read (f i) p := map_sum (readAt α p) f Finset.univ

def detData (ha : 0 < α) : Jet α → Scalar α := (det_fits ha).choose

def adjData (ha : 0 < α) (k j : Index) : Jet α → Scalar α := (defect_fits ha k j).choose

def errorEntry (ha : 0 < α) (i j : Index) (x : Jet α) : Jet α →L[ℝ] Scalar α :=
  ∑ k, (product α (adjData ha k j x)).comp (entry ha i k)

def errorData (ha : 0 < α) (x g : Jet α) : Array3 α := fun i j => errorEntry ha i j x g

def sourceData (ha : 0 < α) (x : Jet α) : Array3 α :=
  fun i j => if i = j then detData ha x else 0

def source (R : Inverse α) (ha : 0 < α) (x : Jet α) : Jet α :=
  reconstruct R (sourceData ha x)

def errorOp (R : Inverse α) (ha : 0 < α) (x : Jet α) : Jet α →L[ℝ] Jet α :=
  -∑ i, ∑ j, (R i j).comp ((if i = j then ∑ k, errorEntry ha k k x else 0) +
    (errorEntry ha i j x - errorEntry ha j i x))

def totalData (ha : 0 < α) (x g : Jet α) : Array3 α :=
  sourceData ha x + divCurl (errorData ha x g)

lemma errorOp_apply (R : Inverse α) (ha : 0 < α) (x g : Jet α) :
    errorOp R ha x g = reconstruct R (divCurl (errorData ha x g)) := by
  simp only [errorOp,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    apply_ite (fun f : Jet α →L[ℝ] Scalar α => f g),ContinuousLinearMap.zero_apply,
    reconstruct,divCurl,errorData]

lemma fixed_sum (R : Inverse α) (ha : 0 < α) (x g : Jet α) :
    source R ha x + errorOp R ha x g = reconstruct R (totalData ha x g) := by
  rw [errorOp_apply,source]
  simp only [totalData,reconstruct,Pi.add_apply,map_add,Finset.sum_add_distrib,neg_add]

lemma source_smooth (R : Inverse α) (ha : 0 < α) : ContDiff ℝ ∞ (source R ha) := by
  have hs (i j) : ContDiff ℝ ∞ (fun x => sourceData ha x i j) := by
    by_cases h : i = j
    · simp only [sourceData,if_pos h]
      exact (det_fits ha).choose_spec.1
    · simp only [sourceData,if_neg h]
      exact contDiff_const
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (R i j).contDiff.comp (hs i j)).neg

lemma error_smooth (R : Inverse α) (ha : 0 < α) : ContDiff ℝ ∞ (errorOp R ha) := by
  have hs (i j) : ContDiff ℝ ∞ (errorEntry ha i j) := by
    refine ContDiff.sum (s := Finset.univ) fun k _ => ?_
    have h : ContDiff ℝ ∞ (adjData ha k j) := (defect_fits ha k j).choose_spec.1
    exact (smooth_partial (product α) h).clm_comp contDiff_const
  have ht (i j : Index) : ContDiff ℝ ∞ (fun x =>
      if i = j then ∑ k, errorEntry ha k k x else 0) := by
    by_cases h : i = j
    · simp only [if_pos h]
      exact ContDiff.sum (fun k _ => hs k k)
    · simp only [if_neg h]
      exact contDiff_const
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.clm_comp
    ((ht i j).add ((hs i j).sub (hs j i)))).neg

lemma error_zero (R : Inverse α) (ha : 0 < α) : errorOp R ha 0 = 0 := by
  have he (i j : Index) : adjData ha i j 0 = 0 := by
    apply read_ext
    intro p
    simp only [adjData,(defect_fits ha i j).choose_spec.2,jacMat_zero,Matrix.adjugate_one,sub_self]
    rfl
  simp [errorOp,errorEntry,he]

def errorMat (x g : Jet α) (p : E) : Fits.Mat3 :=
  coords (grad g p) * (1 - (jacMat x p).adjugate)

lemma error_read (ha : 0 < α) (x g : Jet α) (p : E) (i j : Index) :
    read (errorData ha x g i j) p = errorMat x g p i j := by
  simp only [errorData,errorEntry,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    read_sum,read_product,read_entry,errorMat,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adjData,(defect_fits ha k j).choose_spec.2,mul_comm]

lemma data_read (ha : 0 < α) (x g : Jet α) (p : E) (i j : Index) :
    read (totalData ha x g i j) p =
      (if i = j then (jacMat x p).det - 1 + (errorMat x g p).trace else 0) +
        (errorMat x g p i j - errorMat x g p j i) := by
  have hadd (u v : Scalar α) : read (u+v) p = read u p + read v p := rfl
  have hsub (u v : Scalar α) : read (u-v) p = read u p - read v p := rfl
  have hzero : read (0 : Scalar α) p = 0 := rfl
  by_cases h : i = j <;>
    simp only [totalData,sourceData,divCurl,Pi.add_apply,h,if_true,if_false,hadd,hsub,hzero,
      read_sum,error_read,Matrix.trace,Matrix.diag_apply,detData,(det_fits ha).choose_spec.2,
      add_assoc,zero_add]

end ColdSheet.Three.Local
