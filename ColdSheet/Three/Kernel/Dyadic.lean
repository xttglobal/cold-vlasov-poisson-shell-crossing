/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Kernel.Periodic
import ColdSheet.Three.Before.Periodic
import Mathlib.Tactic.FinCases

/-! Transfer across the eight inverse branches of doubling.
The factor one half keeps the three-dimensional fundamental singularity
unchanged. Third and higher derivatives contract by at least one half. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Kernel

abbrev Bits := Fin 3 → Fin 2

def corner (i : Bits) : E := WithLp.toLp 2 fun j => ((i j).val : ℝ)
def half (i : Bits) (x : E) := (2 : ℝ)⁻¹ • (x + corner i)

def transfer (f : Potential) : Potential := fun x => (2 : ℝ)⁻¹ • ∑ i : Bits, f (half i x)

theorem corner_proj (i : Bits) : proj (corner i) = 0 := by
  funext j
  change (((i j).val : ℝ) : UnitAddCircle) = 0
  simpa only [nsmul_eq_mul, mul_one, AddCircle.coe_period, smul_zero] using
    AddCircle.coe_nsmul (1 : ℝ) (n := (i j).val) (x := 1)

theorem half_twice (i : Bits) (x : E) : proj (half i x + half i x) = proj x := by
  rw [← two_smul ℝ, half, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0),
    proj_add, corner_proj, add_zero]

theorem half_nonzero {x : E} (hx : proj x ≠ 0) (i : Bits) : proj (half i x) ≠ 0 := by
  intro h
  apply hx
  rw [← half_twice i x, proj_add, h, add_zero]

theorem half_even (i : Bits) (x : E) : proj (half i (-x)) = proj (-half i x) := by
  have h : half i (-x) = -half i x + corner i := by
    unfold half
    rw [smul_add, smul_add, smul_neg]
    module
  rw [h, proj_add, corner_proj, add_zero]

private theorem branch_perm {x y : ℝ} (h : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    ∃ e : Equiv.Perm (Fin 2), ∀ i : Fin 2,
      (((2 : ℝ)⁻¹ * (x + (i.val : ℝ))) : UnitAddCircle) =
      (((2 : ℝ)⁻¹ * (y + ((e i).val : ℝ))) : UnitAddCircle) := by
  have hn : ((x-y : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hn
  rw [zsmul_eq_mul, mul_one] at hn
  obtain ⟨k, hk|hk⟩ := Int.even_or_odd' n
  · refine ⟨Equiv.refl _, fun i => ?_⟩
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [hk] at hn
    push_cast at hn
    rw [Equiv.refl_apply, zsmul_eq_mul, mul_one]
    linarith
  · refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    rw [hk] at hn
    push_cast at hn
    fin_cases i
    · exact ⟨k, by norm_num; linarith⟩
    · exact ⟨k+1, by norm_num; linarith⟩

theorem periodic_transfer {f : Potential} (hf : Periodic3 f) : Periodic3 (transfer f) := by
  intro x y hxy
  have h (j : Fin 3) := branch_perm (x := x j) (y := y j) (congrFun hxy j)
  choose e he using h
  let σ : Equiv.Perm Bits := Equiv.piCongrRight e
  unfold transfer
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun i => hf _ _ (funext fun j => he j (i j)))

theorem half_smooth (i : Bits) : ContDiff ℝ ∞ (half i) := by
  unfold half
  fun_prop

theorem smooth_transfer {f : Potential} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (transfer f) :=
  (contDiff_const (c := (2 : ℝ)⁻¹)).smul
    (ContDiff.sum (s := Finset.univ) (f := fun i x => f (half i x))
      (fun i _ => hf.comp (half_smooth i)))

theorem half_deriv (f : Potential) (i : Bits) (x : E) (j : ℕ) :
    iteratedFDeriv ℝ j (fun z => f (half i z)) x =
      ((2 : ℝ)⁻¹)^j • iteratedFDeriv ℝ j f (half i x) := by
  let e : E ≃L[ℝ] E :=
    (Units.mk0 (2 : ℝ)⁻¹ (by norm_num)) • ContinuousLinearEquiv.refl ℝ E
  have h : iteratedFDeriv ℝ j (f ∘ e) (x + corner i) =
      (iteratedFDeriv ℝ j f (e (x + corner i))).compContinuousLinearMap
        (fun _ => e.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using
      e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e (x + corner i))) j
  change iteratedFDeriv ℝ j (fun z => (f ∘ e) (z + corner i)) x = _
  rw [iteratedFDeriv_comp_add_right, h]
  ext1 v
  change iteratedFDeriv ℝ j f (half i x) (fun k => (2 : ℝ)⁻¹ • v k) =
    ((2 : ℝ)⁻¹)^j • iteratedFDeriv ℝ j f (half i x) v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (half i x)).map_smul_univ (fun _ => (2 : ℝ)⁻¹) v

theorem transfer_deriv {f : Potential} {x : E} (j : ℕ)
    (hf : ∀ i, ContDiffAt ℝ ∞ f (half i x)) :
    iteratedFDeriv ℝ j (transfer f) x =
    (2 : ℝ)⁻¹ • ∑ i : Bits, ((2 : ℝ)⁻¹)^j • iteratedFDeriv ℝ j f (half i x) := by
  have h (i : Bits) (_ : i ∈ Finset.univ) :
      ContDiffAt ℝ j (fun z => f (half i z)) x :=
    contDiffAt_infty.mp ((hf i).comp x (half_smooth i).contDiffAt) j
  have hs : ContDiffAt ℝ j (fun z => ∑ i, f (half i z)) x := ContDiffAt.sum h
  unfold transfer
  rw [iteratedFDeriv_const_smul_apply' hs, iteratedFDeriv_fun_sum_apply h]
  simp only [half_deriv]

theorem transfer_decay {f : Potential} (hf : ContDiff ℝ ∞ f) {j : ℕ} (hj : 3 ≤ j)
    {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) (x : E) :
    ‖iteratedFDeriv ℝ j (transfer f) x‖ ≤ (2 : ℝ)⁻¹ * C := by
  rw [transfer_deriv j (fun _ => hf.contDiffAt), norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Bits, ((2 : ℝ)⁻¹)^3 * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)
        (hb _) (norm_nonneg _) (by positivity)
    _ = C := by norm_num [Bits, Fintype.card_fun]; ring

end ColdSheet.Three.Kernel
