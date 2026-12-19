/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Tube
import ColdSheet.Three.Weak.Spatial

/-! # Summing the two regimes for the moving observation point

Stop at the first label scale comparable with the displacement. Only
the last O(log L) annuli use the weaker tube estimate. -/
noncomputable section
open Set MeasureTheory Real
namespace ColdSheet.Three.Weak
open Geometry Limit

def bigCoefficient : ℝ := 1 + 12 / log 2
def smallCoefficient : ℝ := 1 + 4 / log 2

lemma big_pos : 0 < bigCoefficient := by
  unfold bigCoefficient; have := log_pos (by norm_num : (1:ℝ) < 2); positivity

lemma small_pos : 0 < smallCoefficient := by
  unfold smallCoefficient; have := log_pos (by norm_num : (1:ℝ) < 2); positivity

variable {L r δ b A B C : ℝ}

private theorem log_index (hL : exp 1 ≤ L) :
    ∃ k : ℕ, scale k * L^4 ≤ 1 ∧ (k:ℝ) ≤ smallCoefficient*log L := by
  have hL₁ := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hp := zero_lt_one.trans_le hL₁
  have hl := (le_log_iff_exp_le hp).mpr hL
  have hk : (L^4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (inv_pos.mpr (pow_pos hp 4)) hk
    (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  refine ⟨n+1,(mul_le_mul_of_nonneg_right hn.le (pow_pos hp 4).le).trans_eq
    (inv_mul_cancel₀ (pow_pos hp 4).ne'),?_⟩
  have hlog := log_le_log (inv_pos.mpr (pow_pos hp 4)) hn'
  rw [log_inv,log_pow,log_pow,log_inv] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hmL : (n:ℝ) ≤ 4 / log 2 * log L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₂]
    linarith only [hlog]
  rw [Nat.cast_succ,smallCoefficient]
  linarith only [hl,hmL]

theorem label_indices (hL : exp 1 ≤ L) (hr : exp (-12*L) ≤ r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ m n : ℕ, m ≤ n ∧ (m:ℝ) ≤ bigCoefficient*L ∧
      ((n-m:ℕ):ℝ) ≤ smallCoefficient*log L ∧ scale n ≤ 11*r/δ ∧
      (∀ j < n, 11*r ≤ δ * scale j) ∧ (∀ j < m, L^4*r ≤ δ * scale j) := by
  have hL₁ := (one_le_exp_iff.mpr zero_le_one).trans hL
  have hp := (exp_pos _).trans_le hr
  obtain ⟨j,hj,hj'⟩ := scale_index hL₁
  have h : ∃ n, δ*scale n ≤ 11*r := ⟨j,(mul_le_of_le_one_left (scale_pos j).le hδ1).trans
    (hj.trans (hr.trans (by linarith only [hp])))⟩
  let n := Nat.find h
  have hn : δ*scale n ≤ 11*r := Nat.find_spec h
  have hn' : n ≤ j := Nat.find_min' h ((mul_le_of_le_one_left (scale_pos j).le hδ1).trans
    (hj.trans (hr.trans (by linarith only [hp]))))
  obtain ⟨k,hk,hk'⟩ := log_index hL
  have hlarge (i : ℕ) (hi : i < n) : 11*r ≤ δ*scale i := le_of_not_ge (Nat.find_min h hi)
  refine ⟨n-k,n,Nat.sub_le _ _,(Nat.cast_le.mpr ((Nat.sub_le _ _).trans hn')).trans hj',
    (Nat.cast_le.mpr (by omega : n - (n-k) ≤ k)).trans hk',
    (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hn),hlarge,?_⟩
  intro i hi
  have hh := hlarge (i+k) (by omega)
  have he : scale (i+k) = scale i * scale k := pow_add _ _ _
  rw [he] at hh
  calc
    _ ≤ L^4*(δ*(scale i*scale k)) := mul_le_mul_of_nonneg_left
      ((show r ≤ 11*r by linarith only [hp]).trans hh) (by positivity)
    _ = δ*scale i*(scale k*L^4) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_pos hδ (scale_pos _)).le hk

def withinLabel (S : Set (ℝ × E)) (q : E) (j : ℕ) :=
  {x | x ∈ S ∧ td x.2 q ≤ scale j}

def labelAnn (S : Set (ℝ × E)) (q : E) (j : ℕ) :=
  {x | x ∈ S ∧ td x.2 q ∈ Icc (scale j/2) (scale j)}

theorem label_sum {μ : Measure (ℝ × E)} [IsFiniteMeasure μ]
    {S : Set (ℝ × E)} {q : E} {m n : ℕ} (hmn : m ≤ n)
    (hh : ∀ i, m ≤ i → i < n → μ.real (labelAnn S q i) ≤ B) :
    μ.real (withinLabel S q m) ≤ μ.real (withinLabel S q n) + ((n-m:ℕ):ℝ)*B := by
  induction hmn with
  | refl => simp
  | @step i hmi ih =>
    have hsub : withinLabel S q i ⊆ withinLabel S q (i+1) ∪ labelAnn S q i := by
      intro x hx
      rcases le_total (td x.2 q) (scale i/2) with h|h
      · exact Or.inl ⟨hx.1,by rw [scale_succ]; exact h⟩
      exact Or.inr ⟨hx.1,h,hx.2⟩
    have h := (measureReal_mono (μ := μ) hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (hh i hmi (Nat.lt_succ_self i))))
    have h' := ih fun j hj hj' => hh j hj (Nat.lt_succ_of_lt hj')
    rw [Nat.succ_sub hmi,Nat.cast_succ]
    linarith only [h,h']

end ColdSheet.Three.Weak
