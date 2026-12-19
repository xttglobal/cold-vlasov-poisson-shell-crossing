/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.System
import ColdSheet.Three.Density.Contrast

/-! # Uniform contrast growth up to the first level -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Approx

/-- The normal stays uniformly away from zero on the compact prefix. The gain
is at least one, so the same lower bound controls all temporal secants. -/
private lemma contrast_secants {K : Field} {φ : Potential} {X : Sheet} {T a U : ℝ}
    (hx : Classical K φ X (Ico 0 T)) (hU : U ∈ Ico 0 T) (ha : 0 < a) (i : Fin 3) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ q, ∀ t ∈ Icc 0 U, ∀ s ∈ Icc 0 U, t ≤ s →
      c * (s-t) ≤ a * contrast X i q s - a * contrast X i q t := by
  let f := fun z : ℝ × E => ‖waveNormal X i z.1 z.2‖^2
  have hsub : Icc 0 U ⊆ Ico 0 T := Icc_subset_Ico_right hU.2
  have hf : ContinuousOn f (Icc 0 U ×ˢ cube) :=
    ((normal_smooth hx i).continuousOn.norm.pow 2).mono (prod_mono hsub (subset_univ _))
  obtain ⟨z,hz,hmin⟩ := (isCompact_Icc.prod isCompact_cube).exists_isMinOn
    ⟨(0,rep 0),left_mem_Icc.mpr hU.1,rep_mem _⟩ hf
  have hzpos : 0 < f z := normal_pos hx (hsub hz.1) i z.2
  refine ⟨min 1 (a * f z), lt_min zero_lt_one (mul_pos ha hzpos), min_le_left _ _, ?_⟩
  intro q
  have hd (x : ℝ) (h : x ∈ interior (Icc 0 U)) :
      HasDerivAt (fun u => a * contrast X i q u)
        (a * (gain X i x q * ‖waveNormal X i x q‖^2)) x := by
    rw [interior_Icc] at h
    exact (contrast_deriv hx (Ioo_subset_Ioo_right hU.2.le h) i q).const_mul a
  refine (convex_Icc (0:ℝ) U).mul_sub_le_image_sub_of_le_deriv
    (((state_time hx i q).2.1.mono hsub).const_mul a)
    (fun x h => (hd x h).differentiableAt.differentiableWithinAt) ?_
  intro x h
  rw [(hd x h).deriv]
  have ht := hsub (interior_subset h)
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (gain_ge_one hx ht i q))) ha.le)
  rw [normal_periodic hx ht i q (rep (proj q)) (proj_rep _).symm]
  exact hmin (a := (x,rep (proj q))) ⟨interior_subset h,rep_mem _⟩

theorem first_level {K : Field} {φ : Potential} {X : Sheet} {T a U : ℝ} {i : Fin 3}
    (hx : Classical K φ X (Ico 0 T)) (hU : U ∈ Ico 0 T) (ha : 0 < a)
    (hbig : ∃ q, 1 < a * contrast X i q U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ l : ℕ in atTop, ∃ s ∈ Ioc (0:ℝ) U,
      (∃ q, a * contrast X i q s = 1 - 1/(Real.log l)^2) ∧
      ∀ t ∈ Icc 0 s, ∀ q, c * (1/(Real.log l)^2 + (s-t)) ≤ 1 - |a * contrast X i q t| := by
  obtain ⟨c,hc,hc₁,hgrowth⟩ := contrast_secants hx hU ha i
  let W : ℝ → Field := fun t q => a • amplitude X i t q
  have hw : ContinuousOn (Function.uncurry W) (Ico 0 T ×ˢ univ) :=
    (state_smooth hx i).continuousOn.fst.const_smul a
  have hp : ∀ t ∈ Ico 0 T, Periodic3 (W t) := by
    intro t ht p q he
    unfold W amplitude
    rw [state_periodic hx ht i p q he]
  have h₀ (q : E) : a * contrast X i q 0 = 0 := by
    rw [contrast,(state_initial hx (hU.1.trans_lt hU.2) i q).1]
    exact mul_zero a
  obtain ⟨p,hp₁⟩ := hbig
  have hlog : Tendsto (fun l : ℕ => Real.log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [hlog.eventually (eventually_gt_atTop 1)] with l hl
  have hpow : 1 < (Real.log l)^2 := one_lt_pow₀ hl (by decide)
  have he : 0 ≤ 1/(Real.log l)^2 := div_nonneg zero_le_one (sq_nonneg _)
  have hd : 1 - 1/(Real.log l)^2 ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans hpow)).mpr hpow),sub_le_self _ he⟩
  obtain ⟨s,hs,hh,hbefore⟩ := Density.contrast_time (i := i) hU hd hw hp h₀ ⟨p,hp₁.le⟩
  refine ⟨s,hs,hh,?_⟩
  intro t ht q
  have htU : t ∈ Icc 0 U := ⟨ht.1,ht.2.trans hs.2⟩
  have hnonneg : 0 ≤ a * contrast X i q t := by
    have hm := hgrowth q 0 (left_mem_Icc.mpr hU.1) t htU ht.1
    rw [h₀,sub_zero,sub_zero] at hm
    exact (mul_nonneg hc.le ht.1).trans hm
  have hend : a * contrast X i q s ≤ 1 - 1/(Real.log l)^2 := by
    have hct : ContinuousAt (fun u => a * contrast X i q u) s :=
      continuousAt_const.mul ((state_time hx i q).2.1.continuousAt
        (Ico_mem_nhds hs.1 (hs.2.trans_lt hU.2)))
    apply le_of_tendsto (hct.continuousWithinAt (s := Iio s))
    filter_upwards [Ioo_mem_nhdsLT hs.1] with u hu
    exact (hbefore u (Ioo_subset_Ico_self hu) q).le
  rw [abs_of_nonneg hnonneg,mul_add]
  have hm := hgrowth q t htU s ⟨hs.1.le,hs.2⟩ ht.2
  linarith only [hm,hend,mul_le_of_le_one_left he hc₁]

end ColdSheet.Three.Approx
