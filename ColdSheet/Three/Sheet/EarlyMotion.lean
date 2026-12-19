/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Sheet.EarlyForce
import ColdSheet.Three.Sheet.Unique

/-! # Position and velocity increments for regular sheets -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace ColdSheet.Three.Sheet

variable {K : Field} {φ : Potential} {X Y : Sheet} {a t T U s k L : ℝ}

theorem motion (hX : Regularity X (Icc 0 T)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
      nearMap (X.x s) (X.x t) (L * |t-s|) ∧
      (∀ q, ‖A X t q - A X s q‖ ≤ L * |t-s|) ∧
      (∀ q, ‖X.x t q - X.x s q‖ ≤ L * |t-s|) ∧
      (∀ q, ‖X.v t q - X.v s q‖ ≤ L * |t-s|) := by
  obtain ⟨M,hM⟩ := position_lip_time hX
  obtain ⟨B,hB,hv⟩ := hX.2.2.2
  let C := B + M
  have hC : 0 ≤ C := add_nonneg hB M.coe_nonneg
  refine ⟨C,hC,fun t ht s hs => ?_⟩
  have hp : nearMap (X.x s) (X.x t) (C * |t-s|) := by
    intro q p
    have hd (r : ℝ) (hr : r ∈ Icc 0 T) :=
      ((hX.1 r hr).2.2 q).fun_sub ((hX.1 r hr).2.2 p)
    have hb (r : ℝ) (hr : r ∈ Icc 0 T) : ‖X.v r q-X.v r p‖ ≤ C * td q p := by
      have hh := hv r hr r hr q p
      rw [sub_self,abs_zero,zero_add] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right M.coe_nonneg) (td_nonneg _ _))
    have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs ht
    rwa [Real.norm_eq_abs,mul_right_comm] at h
  refine ⟨hp,fun q => ?_,fun q => ?_,fun q => ?_⟩
  · have hl : LipschitzWith ⟨C*|t-s|,by positivity⟩ (fun p => X.x t p - X.x s p) := by
      apply LipschitzWith.of_dist_le_mul
      intro p r
      rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
      exact (hp p r).trans (mul_le_mul_of_nonneg_left (td_le_norm_sub p r) (by positivity))
    rw [A,A,← fderiv_fun_sub (hX.2.1 t ht q) (hX.2.1 s hs q)]
    exact norm_fderiv_le_of_lipschitz ℝ hl
  · have h := (hM q).dist_le_mul t ht s hs
    rw [dist_eq_norm,Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (abs_nonneg _))
  · have h := hv t ht s hs q q
    rw [td_self,add_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right M.coe_nonneg) (abs_nonneg _))

private lemma ac_velocity (hX : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) (q : E) (g : E →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun z => g (X.v z q)) a t := by
  obtain ⟨M,hM,hl⟩ := hX.2.2.2
  have hv : LipschitzOnWith ⟨M,hM⟩ (fun z => X.v z q) (Icc a t) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz r hr => ?_
    rw [dist_eq_norm,Real.dist_eq]
    change _ ≤ M * |z-r|
    simpa only [td_self,add_zero] using hl z (Icc_subset_Icc ha ht hz) r
      (Icc_subset_Icc ha ht hr) q q
  rw [← uIcc_of_le hat] at hv
  exact (g.lipschitz.comp_lipschitzOnWith hv).absolutelyContinuousOnInterval

theorem velocity_bound (hX : RegularSheet K φ X T) (hY : RegularSheet K φ Y U)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ U) (hUT : U ≤ T) (hv : Y.v a = X.v a)
    (q : E) (hF : ∀ s ∈ Icc a t, Absolute K (X.x s) q → Absolute K (Y.x s) q →
      ‖F K (Y.x s) q - F K (X.x s) q‖ ≤ L) :
    ‖Y.v t q-X.v t q‖ ≤ L * (t-a) := by
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (Y.v t q-X.v t q)
  let f := fun z => g (Y.v z q) - g (X.v z q)
  have hac : AbsolutelyContinuousOnInterval f a t :=
    (ac_velocity hY.2.1 ha hat ht q g).fun_sub (ac_velocity hX.2.1 ha hat (ht.trans hUT) q g)
  have hb : ∀ᵐ s : ℝ, s ∈ uIoc a t → ‖deriv f s‖ ≤ L := by
    rw [uIoc_of_le hat,← ae_restrict_iff' measurableSet_Ioc]
    have hsub : Ioc a t ⊆ Icc 0 U := Ioc_subset_Icc_self.trans (Icc_subset_Icc ha ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub (hY.2.2.2 q),
      ae_restrict_of_ae_restrict_of_subset (hsub.trans (Icc_subset_Icc_right hUT))
        (hX.2.2.2 q)] with s hs hy hx
    have hd : HasDerivAt f (g (F K (Y.x s) q) - g (F K (X.x s) q)) s :=
      (g.hasFDerivAt.comp_hasDerivAt s hy.2).fun_sub (g.hasFDerivAt.comp_hasDerivAt s hx.2)
    rw [hd.deriv,← map_sub]
    exact (g.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans
      (hF s (Ioc_subset_Icc_self hs) hx.1 hy.1))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  rw [hac.integral_deriv_eq_sub,abs_of_nonneg (sub_nonneg.mpr hat)] at hh
  unfold f at hh
  rw [hv,sub_self,sub_zero,← map_sub,he,RCLike.ofReal_real_eq_id,id_eq,norm_norm] at hh
  exact hh

end ColdSheet.Three.Sheet
