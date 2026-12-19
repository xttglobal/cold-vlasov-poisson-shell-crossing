/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Measure
import ColdSheet.Three.Interfaces

/-! # Counting thin strips along a label coordinate

Each strip costs O(ρ⁴/r) in four dimensions. The scalar coordinate
has length O(r), so the sum over a cell costs O(ρ³).
-/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {S : Set Ω} {ρ r M K : ℝ}

lemma finite_cover_count (s : Finset ι) (T : ι → Set Ω)
    (hsub : ∀ x ∈ S, ∃ i ∈ s, x ∈ T i) (h : ∀ i ∈ s, μ.real (T i) ≤ K) :
    μ.real S ≤ s.card * K := by
  have hs : S ⊆ ⋃ i ∈ s, T i := by
    intro x hx
    obtain ⟨i,hi,hT⟩ := hsub x hx
    exact mem_iUnion₂.mpr ⟨i,hi,hT⟩
  refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

lemma floor_strip {x y a : ℝ} (hρ : 0 < ρ) (hx : |x| ≤ a) (hy : |y| ≤ a)
    (h : ⌊(x+a)/ρ⌋₊ = ⌊(y+a)/ρ⌋₊) : |x-y| ≤ ρ := by
  have h₁ := Nat.floor_le (div_nonneg ((by linarith only [(abs_le.mp hx).1] : 0 ≤ x+a)) hρ.le)
  have h₂ := Nat.floor_le (div_nonneg ((by linarith only [(abs_le.mp hy).1] : 0 ≤ y+a)) hρ.le)
  have h₃ := Nat.lt_floor_add_one ((x+a)/ρ)
  have h₄ := Nat.lt_floor_add_one ((y+a)/ρ)
  rw [h] at h₁ h₃
  rw [← div_le_one hρ, ← abs_of_pos hρ, ← abs_div, abs_le]
  rw [sub_div]
  have he : x / ρ - y / ρ = (x+a)/ρ - (y+a)/ρ := by rw [← sub_div,← sub_div, add_sub_add_right_eq_sub]
  rw [he]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma strip_count (hρ : 0 < ρ) (hr : ρ ≤ r) (hM : 0 < M) (hK : 0 ≤ K) (g : Ω → ℝ)
    (hg : ∀ x ∈ S, |g x| ≤ M*r)
    (hd : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, |g x - g y| ≤ ρ) → μ.real T ≤ K) :
    μ.real S ≤ (2*M+1) * (r/ρ) * K := by
  let n := ⌊(2*M*r)/ρ⌋₊ + 1
  let j (x : Ω) := ⌊(g x+M*r)/ρ⌋₊
  let T (i : ℕ) := {x | x ∈ S ∧ j x = i}
  have hsub (x) (hx : x ∈ S) : ∃ i ∈ Finset.range n, x ∈ T i := by
    refine ⟨j x,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_)),hx,rfl⟩
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hg x hx)).2]) hρ.le
  have hb (i) (_ : i ∈ Finset.range n) : μ.real (T i) ≤ K :=
    hd _ (fun x hx => hx.1) fun x hx y hy =>
      floor_strip hρ (hg _ hx.1) (hg _ hy.1) (hx.2.trans hy.2.symm)
  refine (finite_cover_count _ _ hsub hb).trans (mul_le_mul_of_nonneg_right ?_ hK)
  have hr0 := hρ.trans_le hr
  have hdiv := (one_le_div hρ).mpr hr
  rw [Finset.card_range,show n = ⌊(2*M*r)/ρ⌋₊ + 1 by rfl, Nat.cast_add,Nat.cast_one]
  refine (add_le_add (Nat.floor_le (by positivity : 0 ≤ (2*M*r)/ρ)) hdiv).trans_eq ?_
  ring

theorem cell_count : ∃ C : ℝ, 0 < C ∧ ∀ (w : Window) (t M D r ρ : ℝ),
    0 < M → 0 < D → 0 < ρ → ρ ≤ r → ∀ S : Set (ℝ × E), ∀ g : ℝ × E → ℝ,
    (∀ x ∈ S, |g x| ≤ M*r) →
    (∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ ρ → td x.2 y.2 + |(x.1-y.1)*r| ≤ D*ρ) →
    ((volume.restrict (w.interval t)).prod dq).real S ≤ C * (2*M+1) * D^4 * ρ^3 := by
  obtain ⟨C,hC,h⟩ := diameter_volume
  refine ⟨C,hC,fun w t M D r ρ hM hD hρ hr S g hg hh => ?_⟩
  have hr0 := hρ.trans_le hr
  let μ := (volume.restrict (w.interval t)).prod dq
  haveI : IsFiniteMeasure (volume.restrict (w.interval t)) := by
    unfold Window.interval
    infer_instance
  have ht (T : Set (ℝ × E)) (hT : T ⊆ S) (hl : ∀ x ∈ T, ∀ y ∈ T, |g x - g y| ≤ ρ) :
      μ.real T ≤ C * (D*ρ/r) * (D*ρ)^3 := by
    refine h _ T _ _ (by positivity) (by positivity) fun x hx y hy => ?_
    have hb := hh _ (hT hx) _ (hT hy) (hl _ hx _ hy)
    rw [abs_mul,abs_of_pos hr0] at hb
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans hb,
      (le_div_iff₀ hr0).mpr ((le_add_of_nonneg_left (td_nonneg _ _)).trans hb)⟩
  refine (strip_count hρ hr hM (by positivity) g hg ht).trans_eq ?_
  field_simp

end ColdSheet.Three.Geometry
