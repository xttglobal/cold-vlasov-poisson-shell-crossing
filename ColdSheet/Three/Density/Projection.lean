/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Tails
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A differential inequality tested on finite tails -/
noncomputable section
open Set Real
open scoped ContDiff
namespace ColdSheet.Three.Density

def tailTest (N n : ℕ) (q v : ℕ → E) (l : ℕ → StrongDual ℝ E) (g : Field) : ℝ :=
  ∑ j ∈ Finset.range n, (scale (N+j))⁻¹ * l j (secondDiff g (q j) (v j))

lemma tailTest_le {N n : ℕ} {q v : ℕ → E} {l : ℕ → StrongDual ℝ E}
    (hv : ∀ j, ‖v j‖ ≤ scale (N+j)) (hl : ∀ j, ‖l j‖ ≤ 1)
    {g : Field} (hp : Periodic3 g) (hc : ContDiff ℝ ∞ g) :
    ‖tailTest N n q v l g‖ ≤ ∑ j ∈ Finset.range n, modulus g (scale (N+j)) := by
  obtain ⟨M,hM⟩ := hp.bounded hc.continuous
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_inv,Real.norm_of_nonneg (scale_pos _).le]
  apply (inv_mul_le_iff₀ (scale_pos _)).mpr
  have h := (l j).le_of_opNorm_le (hl j) (secondDiff g (q j) (v j))
  rw [one_mul] at h
  exact h.trans (diff_le_modulus hM (scale_pos _) _ _ (hv j))

lemma tailTest_deriv (N n : ℕ) (q v : ℕ → E) (l : ℕ → StrongDual ℝ E)
    {f : ℝ → Field} {g : Field} {s : ℝ} {I : Set ℝ}
    (hf : ∀ p, HasDerivWithinAt (fun u => f u p) (g p) I s) :
    HasDerivWithinAt (fun u => tailTest N n q v l (f u)) (tailTest N n q v l g) I s := by
  refine HasDerivWithinAt.fun_sum
    (A := fun j u => (scale (N+j))⁻¹ * l j (secondDiff (f u) (q j) (v j)))
    (A' := fun j => (scale (N+j))⁻¹ * l j (secondDiff g (q j) (v j))) ?_
  intro j _
  have hd := ((hf (q j + v j)).add (hf (q j - v j))).sub ((hf (q j)).const_smul (2:ℝ))
  exact ((l j).hasFDerivAt.comp_hasDerivWithinAt s hd).const_mul _

lemma tail_sum_le {f : Field} (hc : ContDiff ℝ ∞ f) (hp : Periodic3 f) (N n : ℕ) :
    ∑ j ∈ Finset.range n, modulus f (scale (N+j)) ≤ seminorm f := by
  have hm (j) := modulus_nonneg f (scale_pos j).le
  exact (shifted_sum_le hm N n).trans
    ((summable_smooth hc hp.derivative).sum_le_tsum _ (fun j _ => hm j))

theorem test_comparison {f g : ℝ → Field} {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (hf : ∀ s ∈ Icc 0 t, Periodic3 (f s) ∧ ContDiff ℝ ∞ (f s))
    (hg : ∀ s ∈ Ico 0 t, Periodic3 (g s) ∧ ContDiff ℝ ∞ (g s))
    (hd : ∀ s ∈ Icc 0 t, ∀ p, HasDerivWithinAt (fun u => f u p) (g s p) (Icc 0 t) s)
    {d R : ℝ} (h₀ : seminorm (f 0) ≤ d)
    (hder : ∀ s ∈ Ico 0 t, ∀ n, ∑ j ∈ Finset.range n, modulus (g s) (scale (N+j))
      ≤ d * exp (R*s) * R) (n : ℕ) :
    ∑ j ∈ Finset.range n, modulus (f t) (scale (N+j)) ≤ d * exp (R*t) := by
  obtain ⟨hp,hc⟩ := hf t (right_mem_Icc.mpr ht)
  choose q v hv he using fun j => modulus_attained hp hc.continuous (scale_pos (N+j))
  choose l hl hl' using fun j => exists_dual_vector'' ℝ (secondDiff (f t) (q j) (v j))
  let P := tailTest N n q v l
  have hP (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun u => P (f u)) (P (g s)) (Icc 0 t) s :=
    tailTest_deriv _ _ _ _ _ (hd s hs)
  have hb (s : ℝ) : HasDerivAt (fun u => d * exp (R*u)) (d * exp (R*s) * R) s :=
    ((((hasDerivAt_id' s).const_mul R).exp).const_mul d).congr_deriv (by ring)
  have hi : ‖P (f 0)‖ ≤ d * exp (R*0) := by
    obtain ⟨hp₀,hc₀⟩ := hf 0 (left_mem_Icc.mpr ht)
    rw [mul_zero,exp_zero,mul_one]
    exact (tailTest_le (q := q) hv hl hp₀ hc₀).trans ((tail_sum_le hc₀ hp₀ N n).trans h₀)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs => (hP s hs).continuousWithinAt)
    (fun s hs => (hP s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) hi hb
    (fun s hs => (tailTest_le (q := q) hv hl (hg s hs).1 (hg s hs).2).trans (hder s hs n))
    (right_mem_Icc.mpr ht)
  have het : (∑ j ∈ Finset.range n, modulus (f t) (scale (N+j))) = P (f t) := by
    unfold P tailTest
    exact Finset.sum_congr rfl fun j _ => by rw [he,hl',RCLike.ofReal_real_eq_id]; rfl
  rw [het]
  exact (le_abs_self _).trans h

lemma low_modes {d : ℝ} (hd : 0 < d) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : Field, (∀ q, ‖g q‖ < ε) →
      ∑ j ∈ Finset.range N, modulus g (scale j) ≤ d := by
  let w := fun j => (scale j)⁻¹ * 4
  let W := ∑ j ∈ Finset.range N, w j
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ =>
    mul_nonneg (inv_nonneg.mpr (scale_pos j).le) (by norm_num)
  let ε := d / (W+1)
  have he : 0 < ε := div_pos hd (add_pos_of_nonneg_of_pos hW zero_lt_one)
  refine ⟨ε,he,?_⟩
  intro g hg
  have hl (j) : modulus g (scale j) ≤ w j * ε := by
    refine modulus_le _ (scale_pos j) ?_
    intro q v _
    refine (diff_le_of_bounded (fun p => (hg p).le) q v).trans_eq ?_
    unfold w
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (scale_pos j).ne',one_mul]
  refine (Finset.sum_le_sum (fun j _ => hl j)).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
    (mul_div_cancel₀ d (add_pos_of_nonneg_of_pos hW zero_lt_one).ne')

lemma combine_modes {g : Field} {N : ℕ} {d x : ℝ}
    (hl : ∑ j ∈ Finset.range N, modulus g (scale j) ≤ d)
    (hh : ∀ n, ∑ j ∈ Finset.range n, modulus g (scale (N+j)) ≤ x) :
    seminorm g ≤ d+x := by
  refine Real.tsum_le_of_sum_range_le (fun j => modulus_nonneg _ (scale_pos j).le) ?_
  intro n
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left n N))
    (fun j _ _ => modulus_nonneg g (scale_pos j).le)).trans ?_
  rw [Finset.sum_range_add]
  exact add_le_add hl (hh n)

end ColdSheet.Three.Density
