/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Local.Physical
import ColdSheet.Three.Local.Schauder

/-! Recover a mean-zero field from the trace and antisymmetric part of
its derivative. Symmetry of the Newtonian Hessian cancels the cross terms. -/
noncomputable section
open Set MeasureTheory ColdSheet.Three.Density
open scoped Matrix ContDiff
namespace ColdSheet.Three.Local

abbrev Index := Fin 3
abbrev Array3 (α : ℝ) := Index → Index → Scalar α
abbrev Inverse (α : ℝ) := Index → Index → Scalar α →L[ℝ] Jet α
variable {α : ℝ} {Γ K} {R : Inverse α}

def Realizes (K : Field) (R : Inverse α) : Prop :=
  ∀ i j r x, val (R i j r) x = convolution K (read r) x j • axes i

theorem inverse_exists (hg : IsGreen Γ K) (ha : α ∈ Ioo (0:ℝ) 1) :
    ∃ R : Inverse α, Realizes K R := by
  choose R hR using fun (i j : Index) => conv_operator hg ha
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).smulRight (axes i))
  exact ⟨R,fun i j r x => congrFun (hR i j r) x⟩

def deformation (ha : 0 < α) (g : Jet α) : Array3 α := fun i j => entry ha i j g

def divCurl (M : Array3 α) : Array3 α := fun i j =>
  (if i = j then ∑ k, M k k else 0) + (M i j - M j i)

def reconstruct (R : Inverse α) (M : Array3 α) : Jet α := -∑ i, ∑ j, R i j (M i j)

lemma inverse_entry (hg : IsGreen Γ K) (hR : Realizes K R)
    (ha : 0 < α) (g : Jet α) (hs : ContDiff ℝ ∞ (val g)) (x : E) (i j k l : Index) :
    val (R i j (deformation ha g k l)) x =
      coords (fderiv ℝ (convolution K (fun y => val g y k)) x) j l • axes i := by
  let f : Potential := fun y => val g y k
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj k
  have hp : Periodic3 f := fun p q h => congrArg π (val_periodic g p q h)
  have hc : ContDiff ℝ ∞ f := π.contDiff.comp hs
  have he : read (deformation ha g k l) = fun p => fderiv ℝ f p (axes l) := by
    funext p
    change read (entry ha k l g) p = _
    rw [read_entry,coords_apply,show f = π ∘ val g from rfl,
      (π.hasFDerivAt.comp p (val_deriv g p)).fderiv]
    rfl
  rw [hR,he,coords_apply,convolution_direction hg hp hc]

lemma row_sum (hg : IsGreen Γ K) (hR : Realizes K R) (ha : 0 < α) (g : Jet α)
    (hs : ContDiff ℝ ∞ (val g)) (h0 : (∫ q, val g q ∂dq) = 0) (x : E) (i : Index) :
    ∑ j, val (R i j (divCurl (deformation ha g) i j)) x = -val g x i • axes i := by
  let f := fun (k : Index) y => val g y k
  let M := fun (k : Index) => coords (fderiv ℝ (convolution K (f k)) x)
  have hp (k) : Periodic3 (f k) := fun p q h => congrArg (fun z : E => z k) (val_periodic g p q h)
  have hc (k) : ContDiff ℝ ∞ (f k) := (EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.comp hs
  have hsym (k : Index) : M k i k = M k k i := by
    have hh := convolution_symmetric hg (hp k) (hc k) x
    exact congrArg (fun A : Matrix Index Index ℝ => A k i) hh
  have hz : (∫ q, f i q ∂dq) = 0 := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (P.integral_comp_comm (integrable_dq_cont hs.continuous)).trans
      (by rw [h0,map_zero])
  have ht : ∑ j, M i j j = -val g x i := by
    have h := convolution_trace hg (hp i) (hc i) x
    rw [hz,zero_sub] at h
    exact h
  let D := deformation ha g
  have he (j k l) : eval x (R i j (D k l)) = M k j l • axes i :=
    inverse_entry hg hR ha g hs x i j k l
  change ∑ j, eval x (R i j ((if i = j then ∑ k, D k k else 0) + (D i j - D j i))) = _
  simp only [map_add,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,apply_ite,
    map_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,map_sum,he,hsym,← Finset.sum_smul,ht]
  abel

theorem hodge (hg : IsGreen Γ K) (hR : Realizes K R) (ha : 0 < α) (g : Jet α)
    (hs : ContDiff ℝ ∞ (val g)) (h0 : (∫ q, val g q ∂dq) = 0) :
    reconstruct R (divCurl (deformation ha g)) = g := by
  apply ext_val
  intro x
  change eval x (-∑ i, ∑ j, R i j (divCurl (deformation ha g) i j)) = _
  simp only [map_neg,map_sum]
  change -(∑ i, ∑ j, val (R i j (divCurl (deformation ha g) i j)) x) = _
  simp only [row_sum hg hR ha g hs h0,neg_smul,Finset.sum_neg_distrib,neg_neg]
  exact axes.sum_repr (val g x)

end ColdSheet.Three.Local
