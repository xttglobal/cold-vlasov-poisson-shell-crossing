/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Interfaces
import ColdSheet.Three.Torus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # An exponential barrier for logarithmic growth

Minimize a single real parameter on each compact subinterval. Halving the
barrier permits a uniform decrease of that parameter. This avoids taking a
time derivative, or even proving continuity, of a Hölder seminorm. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three.BeforeTime

def barrier (k l t : ℝ) := exp (l * exp (2*k*t))

lemma barrier_deriv (k l t : ℝ) :
    HasDerivAt (barrier k l) (2 * (k * barrier k l t * log (barrier k l t))) t := by
  refine (((((hasDerivAt_id' t).const_mul (2*k)).exp).const_mul l).exp).congr_deriv ?_
  rw [barrier,log_exp]
  ring

lemma barrier_mono {k l s t : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hst : s ≤ t) :
    barrier k l s ≤ barrier k l t :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hst (by positivity))) hl)

lemma barrier_lower {k l t : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    l ≤ barrier k l t := by
  exact (show l ≤ barrier k l 0 by
    simp only [barrier,mul_zero,exp_zero,mul_one]
    exact (le_add_of_nonneg_right one_pos.le).trans (add_one_le_exp l)).trans (barrier_mono hk hl ht)

private lemma barrier_drop {k R d l t : ℝ} (hk : 0 ≤ k) (ht : t ≤ R)
    (hd : 0 < d) (h : d ≤ log 2 / exp (2*k*R)) :
    barrier k l t / 2 ≤ barrier k (l-d) t := by
  have h₁ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*k by positivity))) hd.le).trans
      ((le_div_iff₀ (exp_pos _)).mp h)
  have h₂ : exp (d * exp (2*k*t)) ≤ 2 := (exp_le_exp.mpr h₁).trans_eq (exp_log (by norm_num))
  rw [barrier,barrier,sub_mul,exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) h₂

theorem barrier_close {k L R α : ℝ} {M : ℝ → E → Mat}
    (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hbound : ∃ C : ℝ, ∀ t ∈ Icc 0 R, HolderBound (M t) α C)
    (hboot : ∀ l : ℝ, L ≤ l → (∀ t ∈ Icc 0 R, HolderBound (M t) α (barrier k l t)) →
      ∀ t ∈ Icc 0 R, HolderBound (M t) α (barrier k l t / 2)) :
    ∀ t ∈ Icc 0 R, HolderBound (M t) α (barrier k L t) := by
  let S := {l : ℝ | L ≤ l ∧ ∀ t ∈ Icc 0 R, HolderBound (M t) α (barrier k l t)}
  have hsc : IsClosed S := by
    have he : S = Ici L ∩ ⋂ t : Icc 0 R, ⋂ p : E, ⋂ q : E,
        {l : ℝ | ‖M t.val p - M t.val q‖ ≤ barrier k l t.val * td p q ^ α} := by
      ext l
      simp [S,HolderBound]
    rw [he]
    refine isClosed_Ici.inter (isClosed_iInter fun t => isClosed_iInter fun p =>
      isClosed_iInter fun q => isClosed_le continuous_const ?_)
    exact (continuous_id.mul continuous_const).rexp.mul continuous_const
  have hne : S.Nonempty := by
    obtain ⟨C,hC⟩ := hbound
    refine ⟨max L C,le_max_left _ _,fun t ht p q => ?_⟩
    have h : C ≤ barrier k (max L C) t :=
      (le_max_right _ _).trans (barrier_lower hk (hL.trans (le_max_left _ _)) ht.1)
    exact (hC t ht p q).trans (mul_le_mul_of_nonneg_right h (rpow_nonneg (td_nonneg _ _) _))
  let l := sInf S
  have hl : IsLeast S l := hsc.isLeast_csInf hne ⟨L,fun _ h => h.1⟩
  have hmin : L = l := by
    by_contra he
    have hl' := lt_of_le_of_ne hl.1.1 he
    let d := min (l-L) (log 2 / exp (2*k*R))
    have hd : 0 < d := lt_min (sub_pos.mpr hl') (div_pos (log_pos (by norm_num)) (exp_pos _))
    have hm : l-d ∈ S := by
      refine ⟨le_sub_comm.mpr (min_le_left _ _),fun t ht p q => ?_⟩
      exact (hboot l hl.1.1 hl.1.2 t ht p q).trans (mul_le_mul_of_nonneg_right
        (barrier_drop hk ht.2 hd (min_le_right _ _)) (rpow_nonneg (td_nonneg p q) _))
    exact (not_le_of_gt (sub_lt_self _ hd)) (hl.2 hm)
  rw [hmin]
  exact hl.1.2

end ColdSheet.Three.BeforeTime
