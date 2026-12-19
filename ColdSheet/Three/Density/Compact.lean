/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Spectrum
import ColdSheet.Three.Torus

/-! # Uniform lower bound for the deformation on compact classical intervals -/

noncomputable section
open Set
namespace ColdSheet.Three.Density

theorem lift_derivative {Y : Field} (h : Lift Y) : Periodic3 (fderiv ℝ Y) := by
  intro x y hxy
  have he : (fun z => Y (z+x)) = (fun z => Y (z+y) + (x-y)) := by
    funext z
    have ht : Y (z+x) - (z+x) = Y (z+y) - (z+y) := h _ _ (by rw [proj_add, proj_add, hxy])
    rw [sub_eq_iff_eq_add.mp ht]
    abel
  have hd := congrArg (fun f => fderiv ℝ f (0 : E)) he
  simpa only [fderiv_add_const, fderiv_comp_add_right, zero_add] using hd

lemma injective_of_det (L : Mat) (h : 0 < L.toLinearMap.det) : Function.Injective L := by
  have hu : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h.ne')
  exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)

lemma extend_lower (L : Mat) {c : ℝ} (h : ∀ v, ‖v‖ = 1 → c ≤ ‖L v‖) (v : E) :
    c * ‖v‖ ≤ ‖L v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hv' := norm_pos_iff.mpr hv
  have hm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv'.ne']
  have hn := h _ hm
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)] at hn
  exact (mul_comm _ _).le.trans ((le_inv_mul_iff₀ hv').mp hn)

/-- Positivity of the Jacobian gives a single positive lower expansion
constant in every direction, uniformly through any earlier time. -/
theorem compact_lower {K : Field} {φ : Potential} {X : Sheet} {T t₀ : ℝ}
    (hc : Classical K φ X (Ico 0 T)) (ht : t₀ < T)
    (ha : ContinuousOn (Function.uncurry (A X)) (Ico 0 T ×ˢ univ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 t₀, ∀ q v, c * ‖v‖ ≤ ‖A X t q v‖ := by
  let D := (Icc 0 t₀ ×ˢ cube) ×ˢ Metric.sphere (0 : E) 1
  have hD : IsCompact D := (isCompact_Icc.prod isCompact_cube).prod (isCompact_sphere _ _)
  have hT (z : (ℝ × E) × E) (hz : z ∈ D) : z.1.1 ∈ Ico 0 T :=
    ⟨hz.1.1.1,hz.1.1.2.trans_lt ht⟩
  let f := fun z : (ℝ × E) × E => ‖A X z.1.1 z.1.2 z.2‖
  have hcont : ContinuousOn f D :=
    ((ha.comp continuousOn_fst (fun z hz => ⟨hT z hz, mem_univ _⟩)).clm_apply continuousOn_snd).norm
  have hp : ∀ z ∈ D, 0 < f z := by
    intro z hz
    have hn : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
    have hi := injective_of_det _ (hc.2 _ (hT z hz) z.1.2)
    apply norm_pos_iff.mpr
    intro he
    have hz' := hi (he.trans (map_zero _).symm)
    rw [hz', norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨c,hc',hb⟩ := hD.exists_forall_le' hcont hp
  refine ⟨c,hc',?_⟩
  intro t ht' q
  have hper : Periodic3 (A X t) :=
    lift_derivative (hc.1.2.1 t ⟨ht'.1,ht'.2.trans_lt ht⟩).1
  rw [hper q (rep (proj q)) (proj_rep _).symm]
  apply extend_lower
  intro v hv
  exact hb ((t,rep (proj q)),v) ⟨⟨ht',rep_mem _⟩, by simpa [Metric.mem_sphere] using hv⟩

end ColdSheet.Three.Density
