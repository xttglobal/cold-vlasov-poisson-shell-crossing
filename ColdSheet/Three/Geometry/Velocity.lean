/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.LipAE
import ColdSheet.Three.Geometry.Approach
import ColdSheet.Three.Geometry.Inverse
import ColdSheet.Three.Geometry.Fibre
import ColdSheet.Three.Volume

/-! # The velocity tolerance in Section 5.2 controls every pair of labels -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace ColdSheet.Three.Geometry

lemma periodic_ae {P : E → Prop} (hp : Periodic3 P) (h : ∀ᵐ q ∂dq, P q) :
    ∀ᵐ q ∂volume, P q := by
  have h' : ∀ᵐ q ∂torusVolume, P (rep q) :=
    ae_of_ae_map measurable_rep.aemeasurable h
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h')
  apply ae_iff.mpr
  refine measure_mono_null (fun x hx => ?_) (proj_null hm hz)
  exact hN (show ¬P (rep (proj x)) by rw [hp _ _ (proj_rep _)]; exact hx)

lemma periodic_deriv {f : Field} (hf : Periodic3 f) : Periodic3 (fderiv ℝ f) := by
  intro p q hpq
  have he : (fun x => f (x + (q-p))) = f := by
    funext x
    exact hf _ _ (by rw [proj_add, proj_sub, hpq, sub_self, add_zero])
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := p) (q-p)
  rwa [he, show p + (q-p) = q by abel] at h

lemma lift_deriv {f : Field} (hf : Lift f) : Periodic3 (fderiv ℝ f) := by
  intro p q hpq
  have he : (fun x => f (x + (q-p))) = fun x => f x + (q-p) := by
    funext x
    exact translate hf (by rw [proj_sub, hpq, sub_self]) x
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := p) (q-p)
  rwa [he, fderiv_add_const, show p + (q-p) = q by abel] at h

variable {K : Field} {φ : Potential} {X : Sheet} {τ : ℝ}

lemma endpoint_periodic (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    Lift (X.x τ) ∧ Periodic3 (X.v τ) := by
  constructor
  · intro p q he
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hi.2.1 p).1.sub (tendsto_const_nhds (x := p)))
      ((hi.2.1 q).1.sub (tendsto_const_nhds (x := q))) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ] with t ht
    exact (hc.1.2.1 t (Ioo_subset_Ico_self ht)).1 _ _ he
  · intro p q he
    refine tendsto_nhds_unique_of_eventuallyEq (hi.2.1 p).2 (hi.2.1 q).2 ?_
    filter_upwards [Ioo_mem_nhdsLT hτ] with t ht
    exact (hc.1.2.1 t (Ioo_subset_Ico_self ht)).2.1 _ _ he

lemma endpoint_lip (hτ : 0 < τ) (hi : Inputs X τ) :
    ∃ C : ℝ≥0, LipschitzWith C (X.v τ) := by
  obtain ⟨B,hB,h⟩ := (hi.2.2.2.2 (1/2) (by constructor <;> norm_num)).2.2
  refine ⟨⟨B + ‖DV X τ 0‖, add_nonneg hB.le (norm_nonneg _)⟩,
    lipschitzWith_of_nnnorm_fderiv_le hi.2.2.2.1 fun q => ?_⟩
  have h1 := (h τ ⟨hτ.le,le_rfl⟩).2 q 0
  have h2 : td q 0 ^ ((1:ℝ)/2) ≤ 1 :=
    Real.rpow_le_one (td_nonneg q 0) (td_le_one q 0) (by norm_num)
  have h3 := h1.trans (mul_le_of_le_one_right hB.le h2)
  change ‖DV X τ q‖ ≤ B + ‖DV X τ 0‖
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans h3)

lemma velocity_lip {Y : Sheet} {I : Set ℝ} (h : LipVelocity Y I) {s : ℝ} (hs : s ∈ I) :
    ∃ C : ℝ≥0, LipschitzWith C (Y.v s) := by
  obtain ⟨L,hl,hL⟩ := h
  refine ⟨⟨L,hl⟩, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have he := hL s hs s hs p q
  rw [sub_self,abs_zero,zero_add] at he
  exact he.trans (mul_le_mul_of_nonneg_left (td_le_norm_sub p q) hl)

theorem tolerance {f g : Field} {B C : ℝ≥0} {η : ℝ}
    (hf : LipschitzWith B f) (hg : LipschitzWith C g)
    (hpf : Periodic3 f) (hpg : Periodic3 g)
    (h : ∀ᵐ q ∂dq, ‖fderiv ℝ f q - fderiv ℝ g q‖ ≤ η) :
    ∀ p q, ‖(f-g) p - (f-g) q‖ ≤ η * ‖p-q‖ := by
  have he : ∀ᵐ q ∂volume, ‖fderiv ℝ f q - fderiv ℝ g q‖ ≤ η := by
    refine periodic_ae ?_ h
    intro p q he
    dsimp only
    rw [periodic_deriv hpf _ _ he, periodic_deriv hpg _ _ he]
  apply lip_of_ae_bound (f := f-g) (hf.sub hg)
  filter_upwards [he, hf.ae_differentiableAt, hg.ae_differentiableAt] with x hx hfx hgx
  rw [(hfx.hasFDerivAt.sub hgx.hasFDerivAt).fderiv]
  exact hx

theorem class_velocity (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    {Y : Sheet} {w : Window} {t : ℝ} (hw : w.τ = τ) (hy : MapClass X Y w t)
    {s : ℝ} (hs : s ∈ w.interval t) :
    ∀ p q, ‖(Y.v s - X.v τ) p - (Y.v s - X.v τ) q‖ ≤ w.η * ‖p-q‖ := by
  obtain ⟨_,hf⟩ := velocity_lip hy.2.1.2.2.2 hs
  obtain ⟨_,hg⟩ := endpoint_lip hτ hi
  have h := (hy.2.2.2.2.2.2 s hs).2.2.1
  rw [hw] at h
  exact tolerance hf hg (hy.2.1.1 s hs).2.1 (endpoint_periodic hτ hc hi).2 h

end ColdSheet.Three.Geometry
