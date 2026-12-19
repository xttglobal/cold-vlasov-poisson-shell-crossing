/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Rank2.Scalar
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# A rank-2 collapse crosses no faster than linearly: `notes/c0-rank2.md`, Steps 1 and 2, for matrices along a label

Along a label q, A = ∂_qX, V = ∂_qẊ and H = ∇²Φ(X) satisfy A′ = V, V′ = −HA, A(0) = 1, H symmetric with trace 1/det A − 1,
and V(0) = ∇²φ₀ is symmetric for potential data. From this alone, if two directions are not compressed
whenever det A ≤ ε₂ (condition (R2)), then det A(t) ≥ c (T − t), c explicit, when det A > 0 on [0, T).
-/

namespace ColdSheet.Rank2

open Set Real Matrix

/-- 3 × 3 real matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Entrywise derivative of a matrix function. -/
def MHas (F : ℝ → M3) (F' : M3) (t : ℝ) : Prop := ∀ i j, HasDerivAt (fun s => F s i j) (F' i j) t

/-- Entrywise continuity of a matrix function. -/
def MCont (F : ℝ → M3) (s : Set ℝ) : Prop := ∀ i j, ContinuousOn (fun t => F t i j) s

theorem MHas.mul {F G : ℝ → M3} {F' G' : M3} {t : ℝ} (hF : MHas F F' t) (hG : MHas G G' t) :
    MHas (fun s => F s * G s) (F' * G t + F t * G') t := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hF i k).mul (hG k j))
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

theorem MHas.transpose {F : ℝ → M3} {F' : M3} {t : ℝ} (hF : MHas F F' t) :
    MHas (fun s => (F s)ᵀ) F'ᵀ t := fun i j => hF j i

theorem MHas.sub {F G : ℝ → M3} {F' G' : M3} {t : ℝ} (hF : MHas F F' t) (hG : MHas G G' t) :
    MHas (fun s => F s - G s) (F' - G') t := fun i j => (hF i j).sub (hG i j)

theorem MHas.trace {F : ℝ → M3} {F' : M3} {t : ℝ} (hF : MHas F F' t) :
    HasDerivAt (fun s => (F s).trace) F'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum (fun i _ => hF i i)

theorem MCont.mul {F G : ℝ → M3} {s : Set ℝ} (hF : MCont F s) (hG : MCont G s) :
    MCont (fun t => F t * G t) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ (fun k _ => (hF i k).mul (hG k j))

theorem MCont.trace {F : ℝ → M3} {s : Set ℝ} (hF : MCont F s) : ContinuousOn (fun t => (F t).trace) s := by
  simp only [Matrix.trace, Matrix.diag]
  exact continuousOn_finsetSum _ (fun i _ => hF i i)

theorem MCont.det {F : ℝ → M3} {s : Set ℝ} (hF : MCont F s) : ContinuousOn (fun t => (F t).det) s := by
  simp only [Matrix.det_fin_three]
  have := hF
  unfold MCont at this
  fun_prop

theorem MCont.inv {F : ℝ → M3} {s : Set ℝ} (hF : MCont F s) (h0 : ∀ t ∈ s, (F t).det ≠ 0) :
    MCont (fun t => (F t)⁻¹) s := by
  intro i j
  have hadj : ContinuousOn (fun t => (F t).adjugate i j) s := by
    have := hF
    unfold MCont at this
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hF.det.inv₀ h0).mul hadj

theorem MHas.det {F : ℝ → M3} {F' : M3} {t : ℝ} (hF : MHas F F' t) :
    HasDerivAt (fun s => (F s).det) ((F t).adjugate * F').trace t := by
  simp only [Matrix.det_fin_three]
  have h := ((((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
    (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))).add
    (((hF 0 2).mul (hF 1 0)).mul (hF 2 1))
  refine (h.sub (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))).congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.adjugate_fin_three]
  ring

/-- The inverse is differentiable, with derivative −G F′ G. -/
theorem MHas.inv {F : ℝ → M3} {F' : M3} {t : ℝ} (hF : MHas F F' t) (h0 : (F t).det ≠ 0) :
    MHas (fun s => (F s)⁻¹) (-((F t)⁻¹ * F' * (F t)⁻¹)) t := by
  have hd : ∀ i j, DifferentiableAt ℝ (fun s => F s i j) t := fun i j => (hF i j).differentiableAt
  have hD : ∀ i j, DifferentiableAt ℝ (fun s => (F s)⁻¹ i j) t := by
    intro i j
    have hadj : DifferentiableAt ℝ (fun s => (F s).adjugate i j) t := by
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (hF.det.differentiableAt.inv h0).mul hadj
  set G' : M3 := Matrix.of fun i j => deriv (fun s => (F s)⁻¹ i j) t with hG'
  have hG : MHas (fun s => (F s)⁻¹) G' t := fun i j => (hD i j).hasDerivAt
  have hev : ∀ᶠ s in nhds t, (F s).det ≠ 0 := hF.det.continuousAt.eventually_ne h0
  have hz : F' * (F t)⁻¹ + F t * G' = 0 := by
    ext i j
    have h1 := (hF.mul hG) i j
    have h2 : HasDerivAt (fun s => (F s * (F s)⁻¹) i j) 0 t := by
      refine (hasDerivAt_const t ((1 : M3) i j)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)]
    exact h1.unique h2
  have hu : IsUnit (F t).det := isUnit_iff_ne_zero.mpr h0
  have : G' = -((F t)⁻¹ * F' * (F t)⁻¹) := by
    have h3 : F t * G' = -(F' * (F t)⁻¹) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hz
    calc G' = (F t)⁻¹ * (F t * G') := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [h3, Matrix.mul_neg, Matrix.mul_assoc]
  rwa [this] at hG

/-- The deformation gradient along one label of a cold potential flow, up to time T. -/
structure LabelFlow (A V H : ℝ → M3) (T : ℝ) : Prop where
  contA : MCont A (Ico 0 T)
  contV : MCont V (Ico 0 T)
  derivA : ∀ t ∈ Ioo 0 T, MHas A (V t) t
  derivV : ∀ t ∈ Ioo 0 T, MHas V (-(H t * A t)) t
  init : A 0 = 1
  potential : (V 0)ᵀ = V 0
  symm : ∀ t ∈ Ioo 0 T, (H t)ᵀ = H t
  poisson : ∀ t ∈ Ioo 0 T, (H t).trace = 1 / (A t).det - 1
  pos : ∀ t ∈ Ico 0 T, 0 < (A t).det

namespace LabelFlow

variable {A V H : ℝ → M3} {T : ℝ}

/-- The velocity gradient S = V A⁻¹ in Eulerian coordinates. -/
noncomputable def S (A V : ℝ → M3) (t : ℝ) : M3 := V t * (A t)⁻¹

/-- The flow stays a potential flow: AᵀV is symmetric. -/
theorem lagrange (h : LabelFlow A V H T) {t : ℝ} (ht : t ∈ Ico 0 T) : (A t)ᵀ * V t = (V t)ᵀ * A t := by
  have hs : Icc 0 t ⊆ Ico 0 T := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hc : MCont (fun s => (A s)ᵀ * V s) (Icc 0 t) :=
    MCont.mul (fun i j => (h.contA j i).mono hs) (fun i j => (h.contV i j).mono hs)
  have hc' : MCont (fun s => (V s)ᵀ * A s) (Icc 0 t) :=
    MCont.mul (fun i j => (h.contV j i).mono hs) (fun i j => (h.contA i j).mono hs)
  ext i j
  have hd : ∀ u ∈ Ioo 0 t, HasDerivAt (fun s => ((A s)ᵀ * V s) i j - ((V s)ᵀ * A s) i j) 0 u := by
    intro u hu
    have hu' : u ∈ Ioo 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have d := (((h.derivA u hu').transpose.mul (h.derivV u hu')).sub
      ((h.derivV u hu').transpose.mul (h.derivA u hu'))) i j
    refine d.congr_deriv ?_
    have : (V u)ᵀ * V u + (A u)ᵀ * -(H u * A u) - ((-(H u * A u))ᵀ * A u + (V u)ᵀ * V u) = 0 := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, h.symm u hu', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    rw [this]; rfl
  have h1 := le_of_deriv_nonpos ht.1 ((hc i j).sub (hc' i j)) hd (fun _ _ => le_rfl)
  have h2 := le_of_deriv_nonpos (f := fun s => -(((A s)ᵀ * V s) i j - ((V s)ᵀ * A s) i j)) (f' := fun _ => -0)
    ht.1 ((hc i j).sub (hc' i j)).neg (fun u hu => (hd u hu).neg) (fun _ _ => by simp)
  have h3 : ((A 0)ᵀ * V 0) i j - ((V 0)ᵀ * A 0) i j = 0 := by simp [h.init, h.potential]
  simp only [Pi.sub_apply] at h1 h2
  linarith

theorem S_symm (h : LabelFlow A V H T) {t : ℝ} (ht : t ∈ Ico 0 T) : (S A V t)ᵀ = S A V t := by
  have hu : IsUnit (A t).det := isUnit_iff_ne_zero.mpr (h.pos t ht).ne'
  have hut : IsUnit (A t)ᵀ.det := by rwa [Matrix.det_transpose]
  have hl := h.lagrange ht
  unfold S
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  calc (A t)ᵀ⁻¹ * (V t)ᵀ = (A t)ᵀ⁻¹ * ((V t)ᵀ * A t) * (A t)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = V t * (A t)⁻¹ := by
        rw [← hl, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hut, Matrix.one_mul]

theorem deriv_S (h : LabelFlow A V H T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    MHas (S A V) (-H t - S A V t * S A V t) t := by
  have h0 := (h.pos t ⟨ht.1.le, ht.2⟩).ne'
  have d := (h.derivV t ht).mul ((h.derivA t ht).inv h0)
  have e : -(H t * A t) * (A t)⁻¹ + V t * -((A t)⁻¹ * V t * (A t)⁻¹) = -H t - S A V t * S A V t := by
    unfold S
    rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h0), Matrix.mul_one,
      Matrix.mul_neg, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  rw [e] at d
  exact d

theorem deriv_det (h : LabelFlow A V H T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => (A s).det) ((A t).det * (S A V t).trace) t := by
  have h0 := (h.pos t ⟨ht.1.le, ht.2⟩).ne'
  refine (h.derivA t ht).det.congr_deriv ?_
  unfold S
  rw [Matrix.trace_mul_comm (V t), Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, Ring.inverse_eq_inv',
    smul_eq_mul, mul_inv_cancel_left₀ h0]

theorem contS (h : LabelFlow A V H T) : MCont (S A V) (Ico 0 T) :=
  h.contV.mul (h.contA.inv fun t ht => (h.pos t ht).ne')

/-- The sum of the squares of the entries. -/
def sq (M : M3) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem trace_sq_le (M : M3) : M.trace ^ 2 / 3 ≤ sq M := by
  simp only [sq, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 0 - M 2 2), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 0 1),
    sq_nonneg (M 0 2), sq_nonneg (M 1 0), sq_nonneg (M 1 2), sq_nonneg (M 2 0), sq_nonneg (M 2 1)]

theorem trace_mul_self {M : M3} (hM : Mᵀ = M) : (M * M).trace = sq M := by
  have e : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e i j]; ring

/-- Raychaudhuri's equation along the label. -/
theorem deriv_theta (h : LabelFlow A V H T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => (S A V s).trace) (1 - 1 / (A t).det - sq (S A V t)) t := by
  refine (h.deriv_S ht).trace.congr_deriv ?_
  rw [Matrix.trace_sub, Matrix.trace_neg, h.poisson t ht, trace_mul_self (h.S_symm ⟨ht.1.le, ht.2⟩)]
  ring

/-- The covector p = A⁻ᵀ e. -/
noncomputable def cov (A : ℝ → M3) (e : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : ℝ := ∑ j, (A t)⁻¹ j i * e j

/-- Q = |A⁻ᵀ e|². -/
noncomputable def Q (A : ℝ → M3) (e : Fin 3 → ℝ) (t : ℝ) : ℝ := ∑ i, cov A e t i ^ 2

/-- The quadratic form p · S p. -/
noncomputable def form (A V : ℝ → M3) (e : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, cov A e t i * ∑ j, S A V t i j * cov A e t j

theorem deriv_cov (h : LabelFlow A V H T) (e : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin 3) :
    HasDerivAt (fun s => cov A e s i) (-∑ j, S A V t i j * cov A e t j) t := by
  have h0 := (h.pos t ⟨ht.1.le, ht.2⟩).ne'
  have hS : ∀ i j, S A V t j i = S A V t i j := fun i j => congrFun (congrFun (h.S_symm ⟨ht.1.le, ht.2⟩) i) j
  have hG := (h.derivA t ht).inv h0
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hG k i).mul_const (e k))
  refine d.congr_deriv ?_
  have e1 : (A t)⁻¹ * V t * (A t)⁻¹ = (A t)⁻¹ * S A V t := by unfold S; rw [Matrix.mul_assoc]
  rw [e1]
  simp only [cov, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, hS i]
  ring

theorem deriv_Q (h : LabelFlow A V H T) (e : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (Q A e) (-2 * form A V e t) t := by
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h.deriv_cov e ht i).pow 2)
  refine d.congr_deriv ?_
  simp only [form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

theorem cont_Q (h : LabelFlow A V H T) (e : Fin 3 → ℝ) : ContinuousOn (Q A e) (Ico 0 T) := by
  have hG := h.contA.inv fun t ht => (h.pos t ht).ne'
  exact continuousOn_finsetSum _ fun i _ =>
    (continuousOn_finsetSum _ fun k _ => (hG k i).mul continuousOn_const).pow 2

theorem Q_pos (h : LabelFlow A V H T) {e : Fin 3 → ℝ} (he : ∑ i, e i ^ 2 = 1) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < Q A e t := by
  have hn : 0 ≤ Q A e t := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine lt_of_le_of_ne hn fun h0 => ?_
  have hz : ∀ i, cov A e t i = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (cov A e t i))).mp h0.symm i (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hu : IsUnit (A t).det := isUnit_iff_ne_zero.mpr (h.pos t ht).ne'
  have hv : Matrix.vecMul e (A t)⁻¹ = 0 := by
    ext i
    have := hz i
    simp only [cov] at this
    simpa [Matrix.vecMul, dotProduct, mul_comm] using this
  have he0 : e = 0 := by
    have : Matrix.vecMul (Matrix.vecMul e (A t)⁻¹) (A t) = e := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
    rw [← this, hv, Matrix.zero_vecMul]
  rw [he0] at he
  simp at he

theorem form_sq_le (M : M3) (p : Fin 3 → ℝ) :
    (∑ i, p i * ∑ j, M i j * p j) ^ 2 ≤ (∑ i, p i ^ 2) ^ 2 * sq M := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (fun i => ∑ j, M i j * p j)
  have h2 : ∑ i, (∑ j, M i j * p j) ^ 2 ≤ ∑ i, (∑ j, M i j ^ 2) * ∑ j, p j ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) p
  rw [← Finset.sum_mul] at h2
  have h3 : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc _ ≤ _ := h1
    _ ≤ (∑ i, p i ^ 2) * ((∑ i, ∑ j, M i j ^ 2) * ∑ j, p j ^ 2) := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := by unfold sq; ring

/-- Two directions are not compressed below c: σ₂(M) ≥ c, in the variational form. -/
def RankTwo (M : M3) (c : ℝ) : Prop := ∃ x y : Fin 3 → ℝ,
  ∑ i, x i ^ 2 = 1 ∧ ∑ i, y i ^ 2 = 1 ∧ ∑ i, x i * y i = 0 ∧
  ∀ a b : ℝ, c ^ 2 * (a ^ 2 + b ^ 2) ≤ ∑ i, (∑ j, M i j * (a * x j + b * y j)) ^ 2

/-- A rank-2 margin bounds det M · |M⁻ᵀ e| below by c², e the normal of the two directions. -/
theorem RankTwo.normal {M : M3} {c : ℝ} (h : RankTwo M c) (hdet : 0 < M.det) : ∃ e : Fin 3 → ℝ,
    ∑ i, e i ^ 2 = 1 ∧ c ^ 4 ≤ M.det ^ 2 * ∑ i, (∑ j, M⁻¹ j i * e j) ^ 2 := by
  obtain ⟨x, y, hx, hy, hxy, hR⟩ := h
  refine ⟨![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0], ?_, ?_⟩
  · simp only [Fin.sum_univ_three] at hx hy hxy ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * hx + hy - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) * hxy
  set u : Fin 3 → ℝ := fun i => ∑ j, M i j * x j with hu
  set v : Fin 3 → ℝ := fun i => ∑ j, M i j * y j with hv
  set P := ∑ i, u i ^ 2 with hP
  set W := ∑ i, v i ^ 2 with hW
  set R := ∑ i, u i * v i with hRR
  have hquad : ∀ a b : ℝ, c ^ 2 * (a ^ 2 + b ^ 2) ≤ a ^ 2 * P + 2 * a * b * R + b ^ 2 * W := by
    intro a b
    refine (hR a b).trans_eq ?_
    simp only [hP, hW, hRR, hu, hv, Fin.sum_univ_three]
    ring
  have hP1 : c ^ 2 ≤ P := by have := hquad 1 0; linarith
  have hW1 : c ^ 2 ≤ W := by have := hquad 0 1; linarith
  have hdisc := discrim_le_zero (a := P - c ^ 2) (b := 2 * R) (c := W - c ^ 2) fun a => by
    have := hquad a 1; linarith
  unfold discrim at hdisc
  have hgram : c ^ 4 ≤ P * W - R ^ 2 := by nlinarith [sq_nonneg c]
  refine hgram.trans_eq ?_
  have hadj : ∀ i j, M.det * M⁻¹ i j = M.adjugate i j := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, mul_inv_cancel_left₀ hdet.ne']
  have hcol : ∀ (e : Fin 3 → ℝ), M.det ^ 2 * ∑ i, (∑ j, M⁻¹ j i * e j) ^ 2 = ∑ i, (∑ j, M.adjugate j i * e j) ^ 2 := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hadj]
  rw [hcol]
  simp only [hP, hW, hRR, hu, hv, Fin.sum_univ_three]
  simp [Matrix.adjugate_fin_three]
  ring

/-- Steps 1 and 2 of `notes/c0-rank2.md` along one label: with the rank-2 margin, the determinant vanishes no faster than linearly. -/
theorem det_lower (h : LabelFlow A V H T) {c ε Θ t : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hR : ∀ u ∈ Ico 0 T, (A u).det ≤ ε → RankTwo (A u) c) (hΘ : (V 0).trace ≤ Θ) (ht : t ∈ Ico 0 T) :
    min (c ^ 4 * exp (-(3 + √3 * T + T * Θ + T ^ 2 / 2))) ε * ((T - t) / T) ≤ (A t).det := by
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hq0 : 0 ≤ (T - t) / T := div_nonneg (by linarith [ht.2]) hT.le
  have hq1 : (T - t) / T ≤ 1 := by rw [div_le_one hT]; linarith [ht.1]
  by_cases hd : (A t).det ≤ ε
  · obtain ⟨e, he, hα⟩ := (hR t ht hd).normal (h.pos t ht)
    have hQ : ∀ u ∈ Ico 0 T, 0 < Q A e u := fun u hu => h.Q_pos he hu
    have hw : ∀ u ∈ Ioo 0 T, HasDerivAt (fun s => (√(Q A e s))⁻¹)
        ((√(Q A e u))⁻¹ * (form A V e u / Q A e u)) u := by
      intro u hu
      have hp := hQ u ⟨hu.1.le, hu.2⟩
      have hs := Real.sqrt_pos.mpr hp
      refine (((h.deriv_Q e hu).sqrt hp.ne').inv hs.ne').congr_deriv ?_
      have h2 := Real.sq_sqrt hp.le
      rw [h2]
      field_simp
    have h0 : Q A e 0 = 1 := by
      simp only [Q, cov, h.init, inv_one]
      simpa [Matrix.one_apply] using he
    have key := J_lower_scalar (J := fun s => (A s).det) (w := fun s => (√(Q A e s))⁻¹)
      (θ := fun s => (S A V s).trace) (θ' := fun s => 1 - 1 / (A s).det - sq (S A V s))
      (s := fun s => form A V e s / Q A e s) (α := c ^ 2) (Θ := Θ) ht.1 ht.2 (by positivity)
      h.contA.det ((h.cont_Q e).sqrt.inv₀ fun u hu => (Real.sqrt_pos.mpr (hQ u hu)).ne') h.contS.trace h.pos
      (fun u hu => inv_pos.mpr (Real.sqrt_pos.mpr (hQ u hu))) (fun u hu => h.deriv_det hu) hw
      (fun u hu => h.deriv_theta hu) ?_ ?_ (by simp [h.init]) (by simp [h0]) (by simpa [S, h.init] using hΘ) ?_
    · have : (c ^ 2) ^ 2 = c ^ 4 := by ring
      rw [this] at key
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0).trans key
    · intro u hu
      have hp := hQ u ⟨hu.1.le, hu.2⟩
      have hJ := one_div_pos.mpr (h.pos u ⟨hu.1.le, hu.2⟩)
      have : (form A V e u / Q A e u) ^ 2 ≤ sq (S A V u) := by
        rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
        exact form_sq_le _ _
      linarith
    · intro u hu
      have hJ := one_div_pos.mpr (h.pos u ⟨hu.1.le, hu.2⟩)
      have := trace_sq_le (S A V u)
      linarith
    · have hp := hQ t ht
      have hs := Real.sqrt_pos.mpr hp
      have hJ := h.pos t ht
      rw [← div_eq_mul_inv, div_le_iff₀ hs]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hp.le]
      calc (c ^ 2) ^ 2 = c ^ 4 := by ring
        _ ≤ _ := hα
  · push Not at hd
    calc _ ≤ ε * 1 := mul_le_mul (min_le_right _ _) hq1 hq0 hε.le
      _ ≤ _ := by linarith

/-- A label whose density contrast starts growing crosses: while det A > 0, the initial contraction m obeys m sinh t < 3. -/
theorem crossing (h : LabelFlow A V H T) {m t : ℝ} (hm : (V 0).trace ≤ -m) (ht : t ∈ Ico 0 T) :
    m / 3 * sinh t < 1 := by
  have hs : Icc 0 t ⊆ Ico 0 T := fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hs' : ∀ u ∈ Ioo 0 t, u ∈ Ioo 0 T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  refine crossing_scalar (J := fun s => (A s).det) (θ := fun s => (S A V s).trace) ht.1 (h.contA.det.mono hs)
    (h.contS.trace.mono hs) (fun u hu => h.pos u (hs hu)) (fun u hu => h.deriv_det (hs' u hu))
    (fun u hu => h.deriv_theta (hs' u hu)) ?_ (by simp [h.init]) (by simpa [S, h.init] using hm)
  intro u _
  have := trace_sq_le (S A V u)
  linarith

/-- The hypotheses are satisfiable: uniform matter at rest. -/
theorem rest (T : ℝ) : LabelFlow (fun _ => 1) (fun _ => 0) (fun _ => 0) T where
  contA _ _ := continuousOn_const
  contV _ _ := continuousOn_const
  derivA _ _ _ _ := hasDerivAt_const _ _
  derivV _ _ i j := by simpa using hasDerivAt_const _ (0 : ℝ)
  init := rfl
  potential := by simp
  symm _ _ := by simp
  poisson _ _ := by simp
  pos _ _ := by simp

end LabelFlow

/-- The bound is uniform in the label: if every label of a sheet obeys `LabelFlow` with one margin (c, ε) and one bound Θ on
ΔΦ₀, then inf over labels of det ∂_qX(·, t) is at least a fixed multiple of T − t. This is (P2), J ≥ c τ, of `notes/c0-rank2.md`. -/
theorem det_lower_uniform {ι : Type*} {A V H : ι → ℝ → M3} {T c ε Θ : ℝ} (h : ∀ q, LabelFlow (A q) (V q) (H q) T)
    (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε)
    (hR : ∀ q, ∀ u ∈ Ico 0 T, (A q u).det ≤ ε → LabelFlow.RankTwo (A q u) c) (hΘ : ∀ q, (V q 0).trace ≤ Θ) :
    ∃ κ > 0, ∀ q, ∀ t ∈ Ico 0 T, κ * (T - t) ≤ (A q t).det := by
  refine ⟨min (c ^ 4 * exp (-(3 + √3 * T + T * Θ + T ^ 2 / 2))) ε / T, by positivity, fun q t ht => ?_⟩
  refine le_trans (le_of_eq ?_) ((h q).det_lower hc hε (hR q) (hΘ q) ht)
  ring

end ColdSheet.Rank2
