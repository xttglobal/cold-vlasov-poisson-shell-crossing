/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Components
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Smooth Hölder-valued coefficients of the determinant and adjugate. -/
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ColdSheet.Three.Local

variable {α : ℝ}

def Fits (f : Jet α → Potential) : Prop :=
  ∃ c : Jet α → Scalar α, ContDiff ℝ ∞ c ∧ ∀ x p, read (c x) p = f x p

lemma smooth_bilinear {U V W Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : V →L[ℝ] W →L[ℝ] Z) {f : U → V} {g : U → W}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => T (f x) (g x)) :=
  (T.contDiff.comp hf).clm_apply hg

lemma smooth_partial {U V W Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : V →L[ℝ] W →L[ℝ] Z) {f : U → V}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => T (f x)) :=
  T.contDiff.comp hf

namespace Fits
variable {f g : Jet α → Potential}

lemma const (a : ℝ) : Fits (fun (_ : Jet α) _ => a) := by
  obtain ⟨u,he,_⟩ := scalar_mem (α := α) (norm_nonneg a) (f := fun _ => a)
    (fun _ _ _ => rfl) continuous_const (fun _ => le_rfl) (fun p q => by
      rw [sub_self,norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (td_nonneg _ _) _))
  exact ⟨fun _ => u,contDiff_const,fun _ p => congrFun he p⟩

lemma add (hf : Fits f) (hg : Fits g) : Fits (fun x p => f x p + g x p) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  exact ⟨fun x => a x + b x,ha.add hb,fun x p => congrArg₂ (· + ·) (h x p) (k x p)⟩

lemma sub (hf : Fits f) (hg : Fits g) : Fits (fun x p => f x p - g x p) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  exact ⟨fun x => a x - b x,ha.sub hb,fun x p => congrArg₂ (· - ·) (h x p) (k x p)⟩

lemma mul (hf : Fits f) (hg : Fits g) : Fits (fun x p => f x p * g x p) := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,hb,k⟩ := hg
  exact ⟨fun x => product α (a x) (b x),smooth_bilinear (product α) ha hb,
    fun x p => by rw [read_product,h,k]⟩

lemma neg (hf : Fits f) : Fits (fun x p => -f x p) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨fun x => -a x,ha.neg,fun x p => congrArg Neg.neg (h x p)⟩

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

lemma det {M : Jet α → E → Mat3} (h : ∀ i j, Fits (fun x p => M x p i j)) :
    Fits (fun x p => (M x p).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | exact h _ _ | apply add | apply sub | apply mul | apply neg

lemma adj {M : Jet α → E → Mat3} (h : ∀ i j, Fits (fun x p => M x p i j)) (i j : Fin 3) :
    Fits (fun x p => (M x p).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  by_cases hk : k = j
  · simp only [hk,Matrix.updateRow_self]
    exact const _
  · simp only [Matrix.updateRow_ne hk]
    exact h _ _

end Fits

def jacMat (x : Jet α) (p : E) := coords (ContinuousLinearMap.id ℝ E + grad x p)

theorem jacMat_zero (p : E) : jacMat (0 : Jet α) p = 1 := by
  rw [jacMat,show grad (0:Jet α) p = 0 from rfl,add_zero]
  exact LinearMap.toMatrix_id _

theorem jacMat_fits (ha : 0 < α) (i j : Fin 3) :
    Fits (fun (x : Jet α) p => jacMat x p i j) := by
  have h : Fits (fun (x : Jet α) p => coords (grad x p) i j) :=
    ⟨entry ha i j,(entry ha i j).contDiff,fun x p => read_entry ha i j x p⟩
  have he (x : Jet α) (p : E) : jacMat x p i j =
      coords (ContinuousLinearMap.id ℝ E) i j + coords (grad x p) i j := by
    simp only [jacMat,coords_apply]
    rfl
  simp_rw [he]
  exact (Fits.const _).add h

theorem det_fits (ha : 0 < α) : Fits (fun (x : Jet α) p => (jacMat x p).det - 1) :=
  (Fits.det (jacMat_fits ha)).sub (Fits.const _)

theorem defect_fits (ha : 0 < α) (i j : Fin 3) :
    Fits (fun (x : Jet α) p => (1 - (jacMat x p).adjugate) i j) :=
  (Fits.const _).sub (Fits.adj (jacMat_fits ha) i j)

end ColdSheet.Three.Local
