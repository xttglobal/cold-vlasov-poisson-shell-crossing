/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Open

/-! # Summable high-frequency errors on an earlier interval

The envelope of a perturbed sheet is bounded by a geometric reference
profile plus the convolution of the displacement moduli. The latter costs
at most eight times the current error, so no moving envelope is needed.
-/
noncomputable section
open Finset
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma seminorm_zero : seminorm (0 : Field) = 0 := by
  have hm (j : ℕ) : modulus (0 : Field) (scale j) = 0 := by
    apply le_antisymm _ (modulus_nonneg _ (scale_pos j).le)
    exact modulus_le _ (scale_pos j) fun _ _ _ => by simp [secondDiff]
  simp only [seminorm,hm,tsum_zero]

lemma shifted_sum_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (N n : ℕ) :
    ∑ j ∈ range n, f (N+j) ≤ ∑ j ∈ range (N+n), f j := by
  rw [sum_range_add]
  exact le_add_of_nonneg_left (sum_nonneg fun j _ => hf j)

lemma lift_modulus_le {g k : Field} (hg : Lift g) (hk : Lift k)
    (hcg : Continuous g) (hck : Continuous k) (j : ℕ) :
    modulus g (scale j) ≤ modulus k (scale j) + modulus (g-k) (scale j) := by
  obtain ⟨M,hM⟩ := (displacement_periodic hg hk).bounded (hcg.sub hck)
  refine modulus_le _ (scale_pos j) ?_
  intro q v hv
  have he : secondDiff g q v = secondDiff k q v + secondDiff (g-k) q v := by
    simp only [secondDiff, Pi.sub_apply, two_smul]
    abel
  rw [he,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (lift_diff_le_modulus hk hck (scale_pos j) q v hv)
    (diff_le_modulus hM (scale_pos j) q v hv))

lemma periodic_modulus_sub {g k : Field} (hg : Periodic3 g) (hk : Periodic3 k)
    (hcg : Continuous g) (hck : Continuous k) (j : ℕ) :
    modulus (g-k) (scale j) ≤ modulus g (scale j) + modulus k (scale j) := by
  obtain ⟨M,hM⟩ := hg.bounded hcg
  obtain ⟨B,hB⟩ := hk.bounded hck
  refine modulus_le _ (scale_pos j) ?_
  intro q v hv
  have he : secondDiff (g-k) q v = secondDiff g q v - secondDiff k q v := by
    simp only [secondDiff, Pi.sub_apply, two_smul]
    abel
  rw [he,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (diff_le_modulus hM (scale_pos j) q v hv)
    (diff_le_modulus hB (scale_pos j) q v hv))

lemma blur_profile (i j : ℕ) :
    blur i j * (3/4)^j ≤ (3/4)^i := by
  rw [blur,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (by omega)

theorem tail_envelope {g k : Field} (hg : Lift g) (hk : Lift k)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    {B : ℝ} (hb : 0 ≤ B) (hh : HolderBound (fderiv ℝ k) (1/2) B) (N n : ℕ) :
    ∑ i ∈ range n, envelope g (scale (N+i)) ≤
      4*(B+1)*(3/4)^N + 8 * seminorm (g-k) := by
  let m := fun j => modulus (g-k) (scale j)
  have hm (j) : 0 ≤ m j := modulus_nonneg _ (scale_pos j).le
  have hs : Summable m := summable_smooth (g := g-k) (hcg.sub hck)
    (displacement_periodic hg hk).derivative
  let f := fun i j => blur i j * m j
  have hf (i) : Summable (f i) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (blur_nonneg i j) (hm j))
      (fun j => mul_le_of_le_one_left (hm j) (blur_le_one i j)) hs
  have he (i) : envelope g (scale i) ≤ (B+1)*(3/4)^i + ∑' j, f i j := by
    apply ciSup_le
    intro j
    have hs' : scale j ≤ (3/4)^j := pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) j
    have hu : modulus g (scale j) + scale j ≤ (B+1)*(3/4)^j + m j := by
      have ht := modulus_holder (hck.differentiable (by simp)) hb hh j
      unfold m
      linarith only [lift_modulus_le hg hk hcg.continuous hck.continuous j,ht,hs']
    refine (mul_le_mul (blur_bound i j) hu
      (add_nonneg (modulus_nonneg _ (scale_pos j).le) (scale_pos j).le) (blur_nonneg _ _)).trans ?_
    rw [mul_add,mul_left_comm (blur i j) (B+1)]
    exact add_le_add (mul_le_mul_of_nonneg_left (blur_profile _ _) (add_nonneg hb zero_le_one))
      ((hf i).le_tsum j (fun l _ => mul_nonneg (blur_nonneg i l) (hm l)))
  refine (sum_le_sum fun i (_ : i ∈ range n) => he (N+i)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp_rw [pow_add,← mul_assoc,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (geom_le_four n)
      (mul_nonneg (add_nonneg hb zero_le_one) (pow_nonneg (by norm_num) _))).trans_eq (by ring)
  · rw [← Summable.tsum_finsetSum (fun i (_ : i ∈ range n) => hf (N+i))]
    refine (Summable.tsum_le_tsum ?_ (summable_sum (fun i (_ : i ∈ range n) => hf (N+i)))
      (hs.mul_left 8)).trans_eq ?_
    · intro j
      simp only [f, ← sum_mul]
      exact mul_le_mul_of_nonneg_right ((shifted_sum_le (f := fun i => blur i j)
        (fun i => blur_nonneg i j) N n).trans (blur_sum (N+n) j)) (hm j)
    · rw [tsum_mul_left]; rfl

theorem force_tail {g k f h : Field} (hg : Lift g) (hk : Lift k)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k)
    (hf : Periodic3 f) (hh : Periodic3 h) (hcf : Continuous f) (hch : Continuous h)
    {B L : ℝ} (hb : 0 ≤ B) (hr : HolderBound (fderiv ℝ k) (1/2) B) (hL : 0 ≤ L)
    (hf' : ∀ j, modulus f (scale j) ≤ L * envelope g (scale j))
    (hh' : ∀ j, modulus h (scale j) ≤ L * envelope k (scale j)) (N n : ℕ) :
    ∑ i ∈ range n, modulus (f-h) (scale (N+i)) ≤
      8*L * ((B+1)*(3/4)^N + seminorm (g-k)) := by
  have h₁ := tail_envelope hg hk hcg hck hb hr N n
  have h₂ := tail_envelope hk hk hck hck hb hr N n
  rw [sub_self,seminorm_zero,mul_zero,add_zero] at h₂
  refine (sum_le_sum fun i (_ : i ∈ range n) =>
    (periodic_modulus_sub hf hh hcf hch (N+i)).trans
      (add_le_add (hf' (N+i)) (hh' (N+i)))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hL).trans_eq (by ring)

end ColdSheet.Three.Density
