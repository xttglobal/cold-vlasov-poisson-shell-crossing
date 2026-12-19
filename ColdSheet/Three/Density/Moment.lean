/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Norm
import ColdSheet.Three.Before.Time
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # One mean-value estimate for all dyadic scales

At the target time, choose one second difference and one norming functional
per scale. Apply the mean value theorem to the sum of these evaluations.
There is no need to choose extremizers measurably as time varies. -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Density

def moment (q v : ℕ → E) (l : ℕ → StrongDual ℝ E) (n : ℕ) (g : Field) : ℝ :=
  ∑ j ∈ Finset.range n, (scale j)⁻¹ * l j (secondDiff g (q j) (v j))

lemma moment_norm {q v : ℕ → E} {l : ℕ → StrongDual ℝ E} (n : ℕ)
    (hv : ∀ j, ‖v j‖ ≤ scale j) (hl : ∀ j, ‖l j‖ ≤ 1)
    {g : Field} {M : ℝ} (hM : ∀ p, ‖g p‖ ≤ M)
    (hs : Summable fun j => modulus g (scale j)) {c : ℝ} (hc : 0 ≤ c) :
    ‖moment q v l n (c • g)‖ ≤ c * seminorm g := by
  have hh := hs.sum_le_tsum (Finset.range n) (fun j _ => modulus_nonneg g (scale_pos j).le)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh hc))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he : secondDiff (c • g) (q j) (v j) = c • secondDiff g (q j) (v j) := by
    simp only [secondDiff, Pi.smul_apply, smul_sub, smul_add, smul_comm (2:ℝ) c]
  rw [he, map_smul, norm_mul, norm_inv, Real.norm_of_nonneg (scale_pos j).le,
    norm_smul, Real.norm_of_nonneg hc, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (inv_mul_le_iff₀ (scale_pos j)).mpr
  have hd := (l j).le_of_opNorm_le (hl j) (secondDiff g (q j) (v j))
  rw [one_mul] at hd
  exact hd.trans (diff_le_modulus hM (scale_pos j) _ _ (hv j))

lemma moment_deriv (q v : ℕ → E) (l : ℕ → StrongDual ℝ E) (n : ℕ)
    {f : ℝ → Field} {g : Field} {s : ℝ}
    (hf : ∀ p, HasDerivAt (fun u => f u p) (g p) s) :
    HasDerivAt (fun u => moment q v l n (f u)) (moment q v l n g) s := by
  refine HasDerivAt.fun_sum (A := fun j u => (scale j)⁻¹ * l j (secondDiff (f u) (q j) (v j)))
    (A' := fun j => (scale j)⁻¹ * l j (secondDiff g (q j) (v j))) ?_
  intro j _
  have h₂ : HasDerivAt (fun u => (2:ℝ) • f u (q j)) ((2:ℝ) • g (q j)) s :=
    (hf (q j)).const_smul (2:ℝ)
  have hd := ((hf (q j + v j)).add (hf (q j - v j))).sub h₂
  exact ((l j).hasFDerivAt.comp_hasDerivAt s hd).const_mul _

theorem displacement_bound {K : Field} {φ : Potential} {Y : Sheet} {T a t L : ℝ}
    (h : SmoothSheet K φ Y (Ico 0 T)) (ha : 0 < a) (ht : t ∈ Ico a T)
    (hF : ∀ s ∈ Ico a t, (∃ M : ℝ, ∀ p, ‖F K (Y.x s) p‖ ≤ M) ∧
      Summable (fun j => modulus (F K (Y.x s)) (scale j)) ∧
      (t-s)*seminorm (F K (Y.x s)) ≤ L) :
    seminorm (Y.x t - Y.x a) ≤ (t-a) * (seminorm (Y.v a) + L) := by
  have ha' : a ∈ Ico 0 T := ⟨ha.le,ht.1.trans_lt ht.2⟩
  have ht' : t ∈ Ico 0 T := ⟨ha.le.trans ht.1,ht.2⟩
  have hp := displacement_periodic (h.2.1 t ht').1 (h.2.1 a ha').1
  have hc := (slice_smooth h.2.2.1 ht').continuous.sub (slice_smooth h.2.2.1 ha').continuous
  choose q v hv he using fun j => modulus_attained hp hc (scale_pos j)
  choose l hl hl' using fun j => exists_dual_vector'' ℝ (secondDiff (Y.x t - Y.x a) (q j) (v j))
  refine Real.tsum_le_of_sum_range_le (fun j => modulus_nonneg _ (scale_pos j).le) ?_
  intro n
  let f : ℝ → Field := fun s p => Y.x s p + (t-s) • Y.v s p - Y.x a p
  let g : ℝ → Field := fun s => (t-s) • F K (Y.x s)
  have hd (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivAt (fun u => moment q v l n (f u)) (moment q v l n (g s)) s := by
    refine moment_deriv _ _ _ _ fun p => ?_
    have hs' : s ∈ Ico 0 T := ⟨ha.le.trans hs.1,hs.2.trans_lt ht.2⟩
    have hn := Ico_mem_nhds (ha.trans_le hs.1) hs'.2
    have hx := ((h.2.1 s hs').2.2 p).hasDerivAt hn
    have hv' := ((h.2.2.2.2 s hs' p).2).hasDerivAt hn
    have hu : HasDerivAt (fun x : ℝ => t-x) (-1) s := (hasDerivAt_id' s).const_sub t
    exact ((hx.add (hu.smul hv')).sub_const (Y.x a p)).congr_deriv (by simp [g])
  have hb (s : ℝ) (hs : s ∈ Ico a t) : ‖moment q v l n (g s)‖ ≤ L := by
    obtain ⟨⟨M,hM⟩,hsum,hL⟩ := hF s hs
    exact (moment_norm (q := q) n hv hl hM hsum (sub_nonneg.mpr hs.2.le)).trans hL
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hd s hs).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht.1)
  have he₁ : f t = Y.x t - Y.x a := by funext p; simp [f]
  have he₂ : f a = (t-a) • Y.v a := by funext p; simp [f]
  have he₃ : (∑ j ∈ Finset.range n, modulus (Y.x t - Y.x a) (scale j)) =
      moment q v l n (f t) := by
    rw [he₁, moment]
    exact Finset.sum_congr rfl fun j _ => by rw [he, hl', RCLike.ofReal_real_eq_id]; rfl
  have hvp := (h.2.1 a ha').2.1
  have hvc := slice_smooth h.2.2.2.1 ha'
  obtain ⟨M,hM⟩ := hvp.bounded hvc.continuous
  have hi := moment_norm (q := q) n hv hl hM (summable_smooth hvc hvp.derivative)
    (sub_nonneg.mpr ht.1)
  rw [he₃]
  rw [he₂] at hm
  rw [Real.norm_eq_abs] at hm hi
  linarith only [(abs_le.mp hm).2,(abs_le.mp hi).2]

end ColdSheet.Three.Density
