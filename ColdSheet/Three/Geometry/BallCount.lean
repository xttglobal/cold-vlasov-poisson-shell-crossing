/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Annulus
import ColdSheet.Three.Counting

/-! # The cubic space-time ball count, with one logarithm -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window} {τ t : ℝ}

lemma nearby_measure {I : Set ℝ} (hI : MeasurableSet I)
    (hl : ∀ s ∈ I, Lift (Y.x s)) (q : E) (ρ : ℝ) :
    ((volume.restrict I).prod dq).real
      {x : ℝ × E | td (Y.x x.1 q) (Y.x x.1 x.2) ≤ ρ} =
    ((volume.restrict I).prod dq).real (nearby Y I (rep (proj q)) ρ) := by
  apply measureReal_congr
  have ht : ∀ᵐ x ∂(volume.restrict I).prod dq, x.1 ∈ I :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI)
  filter_upwards [ht] with x hx
  apply propext
  change td (Y.x x.1 q) (Y.x x.1 x.2) ≤ ρ ↔
    x.1 ∈ I ∧ td (Y.x x.1 x.2) (Y.x x.1 (rep (proj q))) ≤ ρ
  rw [td_comm, and_iff_right hx]
  unfold td
  rw [lift_td_eq (hl _ hx) (proj_rep _)]

lemma short_time (hy : MapClass X Y w t) (hw : w.h ≤ 1) :
    ∀ s ∈ w.interval t, ∀ u ∈ w.interval t, |s-u| ≤ 1 := by
  intro s hs u hu
  have h₁ := hy.1.2
  unfold Window.interval Window.start at hs hu
  exact abs_le.mpr ⟨by linarith only [hs.1,hu.2,h₁,hw],by linarith only [hs.2,hu.1,h₁,hw]⟩

lemma dyadic_cover {d : ℝ} (hd : d ≤ 1) (n : ℕ) :
    d ≤ scale n ∨ ∃ k ∈ Finset.range n, d ∈ Icc (scale k / 2) (scale k) := by
  induction n with
  | zero => exact Or.inl (by simpa [scale])
  | succ n ih =>
    rcases ih with h | ⟨k,hk,hd'⟩
    · by_cases h' : d ≤ scale (n+1)
      · exact Or.inl h'
      have e : scale (n+1) = scale n / 2 := by simp only [scale,pow_succ,div_eq_mul_inv]
      rw [e] at h'
      exact Or.inr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _),le_of_not_ge h',h⟩
    · exact Or.inr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self _)),hd'⟩

lemma sum_shells {Y : Sheet} {q : E} {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    {B : ℝ} (n : ℕ)
    (hnear : ∀ S : Set (ℝ × E), (∀ z ∈ S, z.1 ∈ I ∧ td z.2 q ≤ scale n) →
      ((volume.restrict I).prod dq).real S ≤ B * scale n ^ 3)
    (hh : ∀ r ∈ Ioc (0:ℝ) 1,
      ((volume.restrict I).prod dq).real (shell Y I q (scale n) r) ≤ B * scale n ^ 3) :
    ((volume.restrict I).prod dq).real (nearby Y I q (scale n)) ≤ B * ((n:ℝ)+1) * scale n ^ 3 := by
  let S := {x : ℝ × E | x.1 ∈ I ∧ td x.2 q ≤ scale n}
  let T := fun k => shell Y I q (scale n) (scale k)
  have hsub : nearby Y I q (scale n) ⊆ S ∪ ⋃ k ∈ Finset.range n, T k := by
    intro x hx
    rcases dyadic_cover (td_le_one x.2 q) n with h | ⟨k,hk,hd⟩
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,hk,hx,hd⟩)
  have hT : ((volume.restrict I).prod dq).real (⋃ k ∈ Finset.range n, T k) ≤
      (n:ℝ) * (B * scale n^3) := by
    have h₁ (k) (_ : k ∈ Finset.range n) :
        ((volume.restrict I).prod dq).real (T k) ≤ B * scale n^3 :=
      hh _ ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum h₁
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hnear S (fun _ h => h)) hT).trans_eq ?_))
  ring

/-- The preview estimate (3.4) in dyadic form, uniformly over the window. -/
theorem ball_count (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ δ → w.C₀ * w.h ≤ δ →
      w.h ≤ 1 → MapClass X Y w t → BallCount Y (w.interval t) D := by
  obtain ⟨δ,C,hδ,hδ1,hC,hann⟩ := annulus_count hτ hc hi
  obtain ⟨R,hR,hdiam⟩ := diameter_volume
  let B := R * (2/δ)^3
  have hB : 0 < B := by unfold B; positivity
  refine ⟨δ,max B C,hδ,lt_max_of_lt_left hB,?_⟩
  intro w Y t hw hη hsm hlen hy q n
  haveI : IsFiniteMeasure (volume.restrict (w.interval t)) := by unfold Window.interval; infer_instance
  rw [nearby_measure (I := w.interval t) measurableSet_Icc (fun s hs => (hy.2.1.1 s hs).1)]
  have hρ : 0 < scale n := pow_pos (by norm_num) _
  have hnear (S : Set (ℝ × E))
      (hS : ∀ z ∈ S, z.1 ∈ w.interval t ∧ td z.2 (rep (proj q)) ≤ scale n/δ) :
      ((volume.restrict (w.interval t)).prod dq).real S ≤ max B C * scale n ^ 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ.le _))
    refine (hdiam _ S (2*(scale n/δ)) 1 (by positivity) one_pos ?_).trans_eq ?_
    · intro x hx y hy'
      refine ⟨(td_triangle _ (rep (proj q)) _).trans ?_,
        short_time hy hlen _ (hS x hx).1 _ (hS y hy').1⟩
      rw [td_comm (rep _),two_mul]
      exact add_le_add (hS x hx).2 (hS y hy').2
    · unfold B
      ring
  refine sum_shells n (fun S hs => hnear S fun z hz =>
    ⟨(hs _ hz).1,(hs _ hz).2.trans (le_div_self hρ.le hδ hδ1)⟩) ?_
  intro r hr
  by_cases h : scale n ≤ δ*r
  · exact (hann w Y t hw hη hsm hy _ (rep_mem _) r hr _ ⟨hρ,h⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.le _))
  · refine hnear _ fun z hz => ⟨hz.1.1,hz.2.2.trans ?_⟩
    rw [le_div_iff₀ hδ, mul_comm]
    exact le_of_not_ge h

end ColdSheet.Three.Geometry
