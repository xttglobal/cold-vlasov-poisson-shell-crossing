/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Regular
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Uniform limits with a common modulus for the velocity

Pass the quadratic remainder to the limit so the time derivative is obtained
at both endpoints as well as in the interior. -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Limit

theorem complete_on {G D : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {S : Set D} {f : ℕ → D → G} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hf : ∀ n m : ℕ, n ≤ m → ∀ z ∈ S, ‖f n z - f m z‖ ≤ b n) :
    ∃ g : D → G, TendstoUniformlyOn f g atTop S ∧ ∀ n, ∀ z ∈ S, ‖f n z - g z‖ ≤ b n := by
  let g (z : D) := limUnder atTop fun n => f n z
  have hg (z : D) (hz : z ∈ S) : Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    exact cauchySeq_of_le_tendsto_0' b (fun n m hnm => by
      rw [dist_eq_norm]; exact hf n m hnm z hz) hb
  have he (n : ℕ) (z : D) (hz : z ∈ S) : ‖f n z - g z‖ ≤ b n := by
    apply le_of_tendsto (tendsto_const_nhds.sub (hg z hz)).norm
    exact (eventually_ge_atTop n).mono fun m hm => hf n m hm z hz
  refine ⟨g,Metric.tendstoUniformlyOn_iff.mpr ?_,he⟩
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (he n z hz).trans_lt hn

variable {X : Sheet} {Z : ℕ → Sheet} {T L B β : ℝ}

def velocityBound (X : Sheet) (T L : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ p q,
    ‖X.v s p - X.v t q‖ ≤ L * (|s-t| + td p q)

theorem velocityBound.time (h : velocityBound X T L) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (q : E) :
    ‖X.v s q - X.v t q‖ ≤ L*|s-t| := by
  simpa only [td_self,add_zero] using h s hs t ht q q

theorem position_remainder (hk : Kinematic X (Icc 0 T)) (hL : 0 ≤ L)
    (hb : velocityBound X T L) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (q : E) :
    ‖X.x s q - X.x t q - (s-t) • X.v t q‖ ≤ L*|s-t| *‖s-t‖ := by
  have hi := uIcc_subset_Icc ht hs
  have hd (u : ℝ) (hu : u ∈ uIcc t s) :
      HasDerivWithinAt (fun r => X.x r q - r • X.v t q)
        (X.v u q - X.v t q) (uIcc t s) u := by
    have h := ((hk u (hi hu)).2.2 q).mono hi
    simpa only [one_smul] using! h.sub (((hasDerivAt_id' u).smul_const (X.v t q)).hasDerivWithinAt)
  have hbound (u : ℝ) (hu : u ∈ uIcc t s) : ‖X.v u q - X.v t q‖ ≤ L*|s-t| :=
    (hb.time (hi hu) ht q).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) hL)
  rw [sub_smul,sub_sub_sub_comm]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    left_mem_uIcc right_mem_uIcc

theorem pass_kinematic (hk : ∀ n, Kinematic (Z n) (Icc 0 T))
    (hL : 0 ≤ L) (hb : ∀ n, velocityBound (Z n) T L)
    (hx : ∀ t ∈ Icc 0 T, ∀ q, Tendsto (fun n => (Z n).x t q) atTop (𝓝 (X.x t q)))
    (hv : ∀ t ∈ Icc 0 T, ∀ q, Tendsto (fun n => (Z n).v t q) atTop (𝓝 (X.v t q))) :
    Kinematic X (Icc 0 T) ∧ velocityBound X T L := by
  have hk' : Kinematic X (Icc 0 T) := by
    intro t ht
    refine ⟨?_,?_,?_⟩
    · intro p q h
      exact tendsto_nhds_unique ((hx t ht p).sub_const p)
        (((hx t ht q).sub_const q).congr' (Eventually.of_forall fun n => (hk n t ht).1 q p h.symm))
    · intro p q h
      exact tendsto_nhds_unique (hv t ht p)
        ((hv t ht q).congr' (Eventually.of_forall fun n => (hk n t ht).2.1 q p h.symm))
    · intro q
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have h0 : Tendsto (fun s => L * |s-t|) (𝓝[Icc 0 T] t) (𝓝 0) := by
        have h : Continuous (fun s : ℝ => L * |s-t|) := by fun_prop
        simpa using (h.continuousWithinAt (s := Icc 0 T) (x := t)).tendsto
      filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds hc)] with s hs hcs
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hcs.le (norm_nonneg _))
      apply le_of_tendsto
        (((hx s hs q).sub (hx t ht q)).sub (tendsto_const_nhds.smul (hv t ht q))).norm
      exact Eventually.of_forall fun n => position_remainder (hk n) hL (hb n) hs ht q
  refine ⟨hk',fun s hs t ht p q => ?_⟩
  exact le_of_tendsto ((hv s hs p).sub (hv t ht q)).norm
    (Eventually.of_forall fun n => hb n s hs t ht p q)

theorem pass_deformation {D : ℝ × E → Mat}
    (hd : ∀ n, ∀ t ∈ Icc 0 T, Differentiable ℝ ((Z n).x t))
    (hc : ∀ n, ContinuousOn (uncurry (A (Z n))) (Icc 0 T ×ˢ univ))
    (hB : ∀ n, ∀ t ∈ Icc 0 T, HolderBound (A (Z n) t) β B)
    (hx : ∀ t ∈ Icc 0 T, ∀ q, Tendsto (fun n => (Z n).x t q) atTop (𝓝 (X.x t q)))
    (hD : TendstoUniformlyOn (fun n => uncurry (A (Z n))) D atTop (Icc 0 T ×ˢ univ)) :
    (∀ t ∈ Icc 0 T, Differentiable ℝ (X.x t)) ∧
    ContinuousOn (uncurry (A X)) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, HolderBound (A X t) β B) ∧
    TendstoUniformlyOn (fun n => uncurry (A (Z n))) (uncurry (A X)) atTop (Icc 0 T ×ˢ univ) := by
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) (q : E) : HasFDerivAt (X.x t) (D (t,q)) q := by
    have hu : TendstoUniformly (fun n => A (Z n) t) (fun p => D (t,p)) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD ε hε] with n hn p
      exact hn (t,p) ⟨ht, mem_univ _⟩
    exact hasFDerivAt_of_tendstoUniformly hu
      (fun n p => (hd n t ht p).hasFDerivAt) (hx t ht) q
  have hu : TendstoUniformlyOn (fun n => uncurry (A (Z n))) (uncurry (A X)) atTop
      (Icc 0 T ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD ε hε] with n hn z hz
    change dist (fderiv ℝ (X.x z.1) z.2) _ < ε
    rw [(hder z.1 hz.1 z.2).fderiv]
    exact hn z hz
  refine ⟨fun t ht q => (hder t ht q).differentiableAt,
    hu.continuousOn (Eventually.of_forall hc).frequently,?_,hu⟩
  intro t ht p q
  have hl (z : E) := hu.tendsto_at (x := (t,z)) ⟨ht,mem_univ _⟩
  exact le_of_tendsto ((hl p).sub (hl q)).norm (Eventually.of_forall fun n => hB n t ht p q)

end ColdSheet.Three.Limit
