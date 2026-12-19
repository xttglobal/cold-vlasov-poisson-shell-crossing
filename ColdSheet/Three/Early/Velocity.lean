/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Acceleration

/-! # Uniform velocity estimates from a crossing window -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Early
open Geometry
variable {Γ χ φ : Potential} {K : Field} {X Y : Sheet} {τ S T L : ℝ} {w : Window}

lemma glue (hs : 0 ≤ S) (hst : S ≤ T)
    (ha : Limit.velocityBound Y S L)
    (hb : ∀ s ∈ Icc S T, ∀ t ∈ Icc S T, ∀ p q,
      ‖Y.v s p - Y.v t q‖ ≤ L * (|s-t| + td p q)) : Limit.velocityBound Y T L := by
  have h (s) (hs' : s ∈ Icc 0 T) (t) (ht : t ∈ Icc 0 T) (hst' : s ≤ t) (p q) :
      ‖Y.v s p - Y.v t q‖ ≤ L * (|s-t| + td p q) := by
    rcases le_total t S with ht'|ht'
    · exact ha s ⟨hs'.1,hst'.trans ht'⟩ t ⟨ht.1,ht'⟩ p q
    rcases le_total S s with h|h
    · exact hb s ⟨h,hs'.2⟩ t ⟨ht',ht.2⟩ p q
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y.v S p) _).trans ?_
    refine le_trans (add_le_add (ha s ⟨hs'.1,h⟩ S ⟨hs,le_rfl⟩ p p)
      (hb S ⟨le_rfl,hst⟩ t ⟨ht',ht.2⟩ p q)) ?_
    rw [td_self,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr ht'),
      abs_of_nonpos (sub_nonpos.mpr hst')]
    exact le_of_eq (by ring)
  intro s hs' t ht p q
  rcases le_total s t with h' | h'
  · exact h _ hs' _ ht h' p q
  rw [norm_sub_rev,abs_sub_comm,td_comm]
  exact h _ ht _ hs' h' q p

theorem global_velocity (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 w.τ)) (hi : Inputs X w.τ)
    (h0 : 0 ≤ w.start) (hs : w.start < w.τ) (hst : w.start < T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass X Y w T →
      Limit.velocityBound Y T L := by
  have hτ := h0.trans_lt hs
  obtain ⟨M,hM,hv⟩ := (Sheet.regular_before hc.1 hs).2.1.2.2.2
  obtain ⟨N,hN⟩ := endpoint_lip hτ hi
  let L := max (M+1) (max w.BF (w.η+N))
  have hm : M+1 ≤ L := le_max_left _ _
  have hbf : w.BF ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hn : w.η+N ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,le_trans (by positivity) hm,?_⟩
  filter_upwards [acceleration hg hχ hc hi h0 hs hst] with ε he Y hy hmY
  have hy' := soft_ico hy
  let d := fun u => Y.v u - X.v u
  have hd (s) (hs' : s ∈ Icc 0 w.start) (p q : E) :
      ‖d s p - d s q‖ ≤ 1 * td p q := by
    have hX := Icc_subset_Ico_right hs hs'
    have hY := Icc_subset_Ico_right hst hs'
    have hp : Periodic3 (d s) := fun x y he => by
      simp only [d,Pi.sub_apply,(hy'.2.1 s hY).2.1 x y he,(hc.1.2.1 s hX).2.1 x y he]
    have hyv := (slice_smooth hy'.2.2.2.1 hY).differentiable (by simp)
    have hxv := (slice_smooth hc.1.2.2.2.1 hX).differentiable (by simp)
    refine periodic_lip hp (fun p q => ?_) p q
    refine (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hyv x).sub (hxv x)) (fun x _ => ?_) (mem_univ q) (mem_univ p)
    rw [fderiv_sub (hyv _) (hxv _)]
    exact (he Y hy s hs' x).2
  refine glue h0 hst.le ?_ ?_
  · intro s hs' t ht p q
    let a := fun u => F (softened K χ ε) (Y.x u) p - F K (X.x u) p
    have hade (u) (hu : u ∈ Icc 0 w.start) :
        HasDerivWithinAt (fun z => d z p) (a u) (Icc 0 w.start) u :=
      (((hy'.2.2.2.2 u (Icc_subset_Ico_right hst hu) p).2).mono (Icc_subset_Ico_right hst)).sub
        (((hc.1.2.2.2.2 u (Icc_subset_Ico_right hs hu) p).2).mono (Icc_subset_Ico_right hs))
    have had := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hade
      (fun u hu => (he Y hy u hu p).1) ht hs'
    rw [Real.norm_eq_abs] at had
    have he' : Y.v s p - Y.v t q = (X.v s p - X.v t q) + (d s p - d t q) := by
      simp only [d,Pi.sub_apply]; abel
    rw [he']
    refine (norm_add_le _ _).trans ?_
    refine le_trans (add_le_add (hv s hs' t ht p q)
      ((norm_sub_le_norm_sub_add_norm_sub _ (d t p) _).trans (add_le_add had (hd t ht p q)))) ?_
    rw [← mul_add,← add_mul]
    exact mul_le_mul_of_nonneg_right hm (add_nonneg (abs_nonneg _) (td_nonneg _ _))
  · intro s hs' t ht p q
    have hp : Periodic3 (Y.v t - X.v w.τ) := fun x y he => by
      simp only [Pi.sub_apply,(hmY.2.1.1 t ht).2.1 x y he,(endpoint_periodic hτ hc hi).2 x y he]
    have hb := periodic_lip hp (class_velocity hτ hc hi rfl hmY ht) p q
    have hn' := periodic_lip (endpoint_periodic hτ hc hi).2
      (fun x y => hN.norm_sub_le x y) p q
    have hs'' := (hmY.2.2.2.2.2.2 s hs').2.2.2.2 t ht p
    rw [mul_add]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y.v t p) _).trans
      (add_le_add (hs''.trans (mul_le_mul_of_nonneg_right hbf (abs_nonneg _))) ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (td_nonneg _ _))
    rw [add_mul]
    simp only [Pi.sub_apply,sub_sub_sub_comm (Y.v t p) (X.v w.τ p) (Y.v t q)] at hb
    exact (norm_le_norm_sub_add _ (X.v w.τ p-X.v w.τ q)).trans (add_le_add hb hn')

end ColdSheet.Three.Early
