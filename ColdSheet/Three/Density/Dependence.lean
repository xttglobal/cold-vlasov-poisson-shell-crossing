/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.CompactStep
import ColdSheet.Three.Density.Interpolate
import ColdSheet.Three.Density.Neighborhood

/-! # Compact dependence in the second-difference norm

We use the L² stability before crossing and test the velocity error only at
the high frequencies. A single exponential barrier controls the sums of
position and velocity errors. -/
noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

variable {K : Field} {Γ φ ψ : Potential} {X Y : Sheet} {T τ a η C b : ℝ}

lemma continuous_norm_difference {u v : ℝ → Field}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 τ ×ˢ univ))
    (hb : b < T) (hb' : b < τ)
    (hp : ∀ t ∈ Ico 0 T, t ∈ Ico 0 τ → Periodic3 (u t - v t)) :
    ContinuousOn (fun s => seminorm (u s - v s)) (Icc 0 b) := by
  have ht : Ico 0 (min T τ) ⊆ Ico 0 T := Ico_subset_Ico_right (min_le_left _ _)
  have ht' : Ico 0 (min T τ) ⊆ Ico 0 τ := Ico_subset_Ico_right (min_le_right _ _)
  exact continuous_seminorm (f := fun s => u s - v s)
    ((hu.mono (prod_mono_left ht)).sub (hv.mono (prod_mono_left ht')))
    (fun s hs => hp _ (ht hs) (ht' hs)) le_rfl (lt_min hb hb')

lemma compact_force_tail (hg : IsGreen Γ K) (hx : Classical K φ X (Ico 0 τ))
    (hy : Classical K ψ Y (Ico 0 T)) {s B L : ℝ} (hs : s ∈ Ico 0 τ) (hs' : s ∈ Ico 0 T)
    (hb : 0 ≤ B) (hr : HolderBound (A X s) (1/2) B) (hL : 0 ≤ L)
    (hf : ∀ j, modulus (F K (Y.x s)) (scale j) ≤ L * envelope (Y.x s) (scale j))
    (hh : ∀ j, modulus (F K (X.x s)) (scale j) ≤ L * envelope (X.x s) (scale j)) (N n : ℕ) :
    ∑ i ∈ Finset.range n, modulus (F K (Y.x s) - F K (X.x s)) (scale (N+i)) ≤
      8*L * ((B+1)*(3/4)^N + seminorm (Y.x s - X.x s)) := by
  have hl := (hy.1.2.1 s hs').1
  have hl' := (hx.1.2.1 s hs).1
  exact force_tail hl hl' (slice_smooth hy.1.2.2.1 hs') (slice_smooth hx.1.2.2.1 hs)
    (force_periodic hg.2.1 hl) (force_periodic hg.2.1 hl')
    (slice_smooth (f := fun t => F K (Y.x t)) hy.1.smooth_force hs').continuous
    (slice_smooth (f := fun t => F K (X.x t)) hx.1.smooth_force hs).continuous
    hb hr hL hf hh N n

theorem compact_dependence (hg : IsGreen Γ K) (hφ : Datum φ) (hx : Classical K φ X (Ico 0 τ))
    (hi : Inputs X τ) (hη : 0 < η) (hC : 0 < C) (hest : BesovEstimate K X τ η C) :
    ∀ a ∈ Ioo 0 τ, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
      ∀ ψ, Datum ψ → bNorm (ψ - φ) < r → ∀ (Y : Sheet) (T : ℝ),
        Classical K ψ Y (Ico 0 T) → ∀ s ∈ Ico 0 T, s ≤ a →
          seminorm (Y.x s - X.x s) ≤ δ ∧ seminorm (Y.v s - X.v s) ≤ δ := by
  intro a ha δ hδ
  obtain ⟨e,he,L,M,hL,hM,hX,hlocal⟩ := compact_neighborhood hg hx hi ha.2 hη hC hest
  obtain ⟨B,hB,hbound⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  let R := 3 + 32*L
  have hR : 3 ≤ R := le_add_of_nonneg_right (mul_nonneg (by norm_num) hL.le)
  have hR' : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 3).trans hR
  obtain ⟨d,hd,hd'⟩ := exists_between (div_pos (lt_min he.1 hδ)
    (mul_pos (by norm_num : (0:ℝ) < 3) (exp_pos (R*a))))
  have hlim : Tendsto (fun n : ℕ => (B+1)*(3/4)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num)).const_mul (B+1)
  obtain ⟨N,hN⟩ := (hlim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨ε,hε,hlow⟩ := low_modes hd N
  obtain ⟨r,hr,hclose⟩ := velocity_close hg hφ hx hM hX hε
  refine ⟨min r d, lt_min hr hd,?_⟩
  intro ψ hψ hnorm Y T hy b hb hba
  let x := fun s => Y.x s - X.x s
  let v := fun s => Y.v s - X.v s
  let f := fun s => F K (Y.x s) - F K (X.x s)
  have hbt := hba.trans_lt ha.2
  have hcx := continuous_norm_difference hy.1.2.2.1 hx.1.2.2.1 hb.2 hbt
    (fun s hs hs' => displacement_periodic (hy.1.2.1 s hs).1 (hx.1.2.1 s hs').1)
  have hcv := continuous_norm_difference hy.1.2.2.2.1 hx.1.2.2.2.1 hb.2 hbt
    (fun s hs hs' => periodic_sub (hy.1.2.1 s hs).2.1 (hx.1.2.1 s hs').2.1)
  have h₀ : x 0 = 0 := by unfold x; rw [hy.1.1.1,hx.1.1.1,sub_self]
  have h₁ : seminorm (v 0) ≤ d := by
    unfold v
    rw [hy.1.1.2,hx.1.1.2,← gradient_difference hφ hψ]
    exact (le_add_of_nonneg_left (Real.iSup_nonneg (fun q => norm_nonneg (u₀ (ψ-φ) q)))).trans
      (lt_min_iff.mp hnorm).2.le
  have hup (s) (hs : s ≤ a) := le_min_iff.mp (threshold_upper hd hR' hs hd')
  refine And.imp (fun h => h.trans (hup b hba).2) (fun h => h.trans (hup b hba).2)
    (early_bootstrap (x := x) (v := v) (R := R) hb.1 hd hcx hcv h₀ h₁ ?_)
  intro t ht hprev
  have hta := ht.2.trans hba
  have hy' : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right (ht.2.trans_lt hb.2)
  have hx' : Icc 0 t ⊆ Ico 0 τ := Icc_subset_Ico_right (hta.trans_lt ha.2)
  have hv (s : ℝ) (hs : s ∈ Icc 0 t) : Periodic3 (v s) ∧ ContDiff ℝ ∞ (v s) :=
    ⟨periodic_sub (hy.1.2.1 s (hy' hs)).2.1 (hx.1.2.1 s (hx' hs)).2.1,
      (slice_smooth hy.1.2.2.2.1 (hy' hs)).sub (slice_smooth hx.1.2.2.2.1 (hx' hs))⟩
  constructor
  · refine close_position ht.1 ?_ hv ?_ hd hR h₀ (fun s hs => (hprev s hs).2)
    · intro s hs
      exact ⟨displacement_periodic (hy.1.2.1 s (hy' hs)).1 (hx.1.2.1 s (hx' hs)).1,
        (slice_smooth hy.1.2.2.1 (hy' hs)).sub (slice_smooth hx.1.2.2.1 (hx' hs))⟩
    · intro s hs p
      exact (((hy.1.2.1 s (hy' hs)).2.2 p).mono hy').sub
        (((hx.1.2.1 s (hx' hs)).2.2 p).mono hx')
  have hne (s) (hs : s ∈ Icc 0 t) :=
    hlocal hy (hy' hs) ⟨hs.1,hs.2.trans hta⟩ ((hprev s hs).1.trans (hup s (hs.2.trans hta)).1)
  have hvb := (hprev t (right_mem_Icc.mpr ht.1)).2.trans ((hup t hta).1.trans he.2)
  have hvel := hclose hψ (lt_min_iff.mp hnorm).1 hy (hx' (right_mem_Icc.mpr ht.1))
    (hy' (right_mem_Icc.mpr ht.1)) hta (fun s hs => (hne s hs).2) hvb
  refine close_velocity (f := f) ht.1 hv ?_ ?_ hd hR' h₁ (hlow _ hvel) ?_
  · intro s hs
    have hsx := hx' (Ico_subset_Icc_self hs)
    have hsy := hy' (Ico_subset_Icc_self hs)
    exact ⟨periodic_sub (force_periodic hg.2.1 (hy.1.2.1 s hsy).1)
      (force_periodic hg.2.1 (hx.1.2.1 s hsx).1),
      (slice_smooth (f := fun t => F K (Y.x t)) hy.1.smooth_force hsy).sub
        (slice_smooth (f := fun t => F K (X.x t)) hx.1.smooth_force hsx)⟩
  · intro s hs p
    exact ((hy.1.2.2.2.2 s (hy' hs) p).2.mono hy').sub
      ((hx.1.2.2.2.2 s (hx' hs) p).2.mono hx')
  · intro s hs n
    have hs' := Ico_subset_Icc_self hs
    have hself := hlocal hx (hx' hs') ⟨hs.1,hs.2.le.trans hta⟩
      (by rw [sub_self,seminorm_zero]; exact he.1.le)
    have hh := compact_force_tail hg hx hy (hx' hs') (hy' hs') hB.le
      (hbound s (Ico_subset_Icc_self (hx' hs'))).1 hL.le (hne s hs').1 hself.1 N n
    exact hh.trans (tail_arithmetic hL.le hd (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3))
      hs.1 hN.le (hprev s hs').1)

end ColdSheet.Three.Density
