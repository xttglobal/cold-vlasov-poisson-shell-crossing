/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Split
import ColdSheet.Three.Geometry.IBP
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # The Hölder coefficients of the tangential part -/
noncomputable section
open Set MeasureTheory NormedSpace
namespace ColdSheet.Three.Geometry

def tanOp (L : Mat) : Mat →L[ℝ] Mat :=
  (recover L).comp ((ContinuousLinearMap.id ℝ Mat).prod 0)

lemma tanOp_eq (L D : Mat) : tanOp L D = tangent L D := rfl

def coeff (ℓ : E →L[ℝ] ℝ) (L : E → Mat) (m : Field) (i j : Fin 3) (u : E) :=
  ℓ ((tangent (L u) (atom i j)) (m u))

lemma tanProj (ℓ : E →L[ℝ] ℝ) (L D : Mat) (v : E) :
    ℓ ((tangent L D) v) = ∑ j, ∑ i, ℓ (tangent L (atom i j) v) * D (axes j) i := by
  rw [← tanOp_eq]
  conv_lhs => rw [decompose D]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,tanOp_eq]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {a B Q C : ℝ} {L : E → Mat} {m : Field} {ℓ : E →L[ℝ] ℝ}

lemma coeff_holder (hℓ : ‖ℓ‖ ≤ 1) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hl : HolderBound L a Q) (hr : ∀ u, ‖recover (L u)‖ ≤ C)
    (hd : ∀ u v, ‖recover (L u) - recover (L v)‖ ≤ C * ‖L u - L v‖)
    (hm : HolderBound m a B) (hb : ∀ u, ‖m u‖ ≤ B) (i j : Fin 3) :
    HolderBound (coeff ℓ L m i j) a (C*(1+Q)*B) := by
  intro u v
  let T (u) := tangent (L u) (atom i j)
  let D : DataSpace := (atom i j,0,0)
  have hD : ‖D‖ = 1 := by simp [D,Prod.norm_def,atom_norm]
  have h₁ : ‖T u‖ ≤ C := ((recover (L u)).le_of_opNorm_le (hr u) D).trans_eq
    (by rw [hD,mul_one])
  have h₂ : ‖T u-T v‖ ≤ C * (Q * td u v^a) := by
    have hh := (recover (L u) - recover (L v)).le_of_opNorm_le (hd u v) D
    rw [hD,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hl u v) hC)
  change ‖ℓ (T u (m u)) - ℓ (T v (m v))‖ ≤ _
  rw [← map_sub]
  have hh := ℓ.le_of_opNorm_le hℓ (T u (m u) - T v (m v))
  rw [one_mul] at hh
  refine hh.trans ?_
  have he : T u (m u) - T v (m v) = T u (m u - m v) + (T u - T v) (m v) := by
    rw [ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (((T u).le_of_opNorm_le h₁ _).trans (mul_le_mul_of_nonneg_left (hm u v) hC))
    (((T u-T v).le_of_opNorm_le h₂ _).trans (mul_le_mul_of_nonneg_left (hb v)
      (mul_nonneg hC (mul_nonneg hQ (Real.rpow_nonneg (td_nonneg u v) a)))))).trans_eq ?_)
  ring

lemma coeff_cont (hL : Continuous (fun u => recover (L u))) (hm : Continuous m)
    (ℓ : E →L[ℝ] ℝ) (i j : Fin 3) : Continuous (coeff ℓ L m i j) :=
  ℓ.continuous.comp ((hL.clm_apply (continuous_const (y := ((atom i j,0,0) : DataSpace)))).clm_apply hm)

lemma tan_cont (hL : Continuous (fun u => recover (L u))) (hm : Continuous m)
    {D : E → Mat} (hd : Continuous D) :
    Continuous (fun u => tangent (L u) (D u) (m u)) :=
  (hL.clm_apply (hd.prodMk continuous_const)).clm_apply hm

lemma sum_pair_bound {f : Fin 3 → Fin 3 → Potential} {R : ℝ}
    (hf : ∀ j i, Integrable (f j i) dq) (hR : ∀ j i, |∫ u, f j i u ∂dq| ≤ R) :
    (∫ u, ∑ j, ∑ i, f j i u ∂dq) ≤ 9 * R := by
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hf j i)]
  have h (j) : (∫ u, ∑ i, f j i u ∂dq) ≤ 3 * R := by
    rw [integral_finsetSum _ (fun i _ => hf j i)]
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (le_abs_self _).trans (hR j i))).trans_eq ?_
    simp
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans_eq ?_
  simp
  ring

lemma tan_sum_bound {D : E → Mat} {R : ℝ}
    (hL : Continuous (fun u => recover (L u))) (hm : Continuous m) (hd : Continuous D)
    (hR : ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∀ i j,
      |∫ u, coeff ℓ L m i j u * (D u) (axes j) i ∂dq| ≤ R) :
    ‖∫ u, tangent (L u) (D u) (m u) ∂dq‖ ≤ 9 * R := by
  obtain ⟨ℓ,hℓ,he⟩ := exists_dual_vector'' ℝ (∫ u, tangent (L u) (D u) (m u) ∂dq)
  change ℓ (∫ u, tangent (L u) (D u) (m u) ∂dq) = ‖∫ u, tangent (L u) (D u) (m u) ∂dq‖ at he
  rw [← he,← ℓ.integral_comp_comm (integrable_dq_cont (tan_cont hL hm hd))]
  have hp (u) := tanProj ℓ (L u) (D u) (m u)
  simp_rw [hp]
  let f (j i : Fin 3) (u : E) := coeff ℓ L m i j u * (D u) (axes j) i
  refine sum_pair_bound (f := f) ?_ (fun j i => hR ℓ hℓ i j)
  intro j i
  have hc := (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
    (hd.clm_apply (continuous_const (y := axes j)))
  exact integrable_dq_cont ((coeff_cont hL hm ℓ i j).mul hc)

end ColdSheet.Three.Geometry
