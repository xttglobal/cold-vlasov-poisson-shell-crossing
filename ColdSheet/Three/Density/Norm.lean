/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.SmoothNorm
import Mathlib.Topology.ContinuousMap.Compact

/-! # The second-difference seminorm on maps and their periodic displacements -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Density

lemma displacement_periodic {g k : Field} (hg : Lift g) (hk : Lift k) : Periodic3 (g-k) := by
  intro x y he
  change g x - k x = g y - k y
  rw [← sub_sub_sub_cancel_right (g x) (k x) x, show g x - x = g y - y from hg x y he,
    show k x - x = k y - y from hk x y he, sub_sub_sub_cancel_right]

lemma modulus_id_sub (g : Field) (r : ℝ) : modulus (g-id) r = modulus g r := by
  have he : secondDiff (g-id) = secondDiff g := by
    funext q v
    simp only [secondDiff, Pi.sub_apply, id, two_smul]
    abel
  rw [modulus, he, modulus]

lemma lift_diff_le_modulus {g : Field} (hg : Lift g) (hc : Continuous g)
    {r : ℝ} (hr : 0 < r) (q h : E) (hh : ‖h‖ ≤ r) :
    ‖secondDiff g q h‖ ≤ r * modulus g r := by
  have hp : Periodic3 (g-id) := fun x y he => hg x y he
  obtain ⟨M,hM⟩ := hp.bounded (hc.sub continuous_id)
  have he : secondDiff g q h = secondDiff (g-id) q h := by
    simp only [secondDiff, Pi.sub_apply, id, two_smul]
    abel
  have hl := diff_le_modulus (g := g-id) hM hr q h hh
  rwa [← he, modulus_id_sub] at hl

lemma seminorm_le_add {g k : Field} (hg : Lift g) (hk : Lift k)
    (hcg : ContDiff ℝ ∞ g) (hck : ContDiff ℝ ∞ k) :
    seminorm g ≤ seminorm k + seminorm (g-k) := by
  have hp := displacement_periodic hg hk
  obtain ⟨M,hM⟩ := hp.bounded (hcg.continuous.sub hck.continuous)
  have h₁ := summable_lift hk hck
  have h₂ := summable_smooth (g := g-k) (hcg.sub hck) hp.derivative
  rw [seminorm, seminorm, seminorm, ← h₁.tsum_add h₂]
  refine (summable_lift hg hcg).tsum_le_tsum ?_ (h₁.add h₂)
  intro j
  apply modulus_le _ (scale_pos j)
  intro q v hv
  have he : secondDiff g q v = secondDiff k q v + secondDiff (g-k) q v := by
    simp only [secondDiff, Pi.sub_apply, two_smul]
    abel
  rw [he, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (lift_diff_le_modulus hk hck.continuous
    (scale_pos j) q v hv) (diff_le_modulus hM (scale_pos j) q v hv))

lemma derivative_displacement {g k : Field} (hp : Periodic3 (g-k))
    (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (q : E) :
    ‖fderiv ℝ g q - fderiv ℝ k q‖ ≤ 3 * seminorm (g-k) := by
  obtain ⟨M,hM⟩ := hp.bounded (hg.continuous.sub hk.continuous)
  have hs := summable_smooth (hg.sub hk) hp.derivative
  have h := derivative_le_seminorm hp hM hs q
  rwa [fderiv_sub (hg.differentiable (by simp) q) (hk.differentiable (by simp) q)] at h

lemma periodic_second {g : Field} (hp : Periodic3 g) (v : E) :
    Periodic3 (fun q => secondDiff g q v) := by
  intro x y he
  change secondDiff g x v = secondDiff g y v
  rw [secondDiff, hp (x+v) (y+v) (by rw [proj_add, proj_add, he]),
      hp (x-v) (y-v) (by rw [proj_sub, proj_sub, he]), hp x y he, secondDiff]

abbrev Domain (r : ℝ) := ↥(cube ×ˢ Metric.closedBall (0 : E) r)

local instance (r : ℝ) : CompactSpace (Domain r) :=
  isCompact_iff_compactSpace.mp (isCompact_cube.prod (isCompact_closedBall _ _))

lemma modulus_eq_norm {g : Field} (hp : Periodic3 g) (hc : Continuous g)
    {r : ℝ} (hr : 0 < r) {f : C(Domain r, E)}
    (hf : ∀ z, f z = secondDiff g z.val.1 z.val.2) : modulus g r = r⁻¹ * ‖f‖ := by
  obtain ⟨M,hM⟩ := hp.bounded hc
  apply le_antisymm
  · refine modulus_le g hr ?_
    intro q v hv
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    let z : Domain r := ⟨(rep (proj q), v),rep_mem _, by simpa [Metric.mem_closedBall] using hv⟩
    have h := f.norm_coe_le_norm z
    rw [hf] at h
    exact (congrArg norm (periodic_second hp v q z.val.1 (proj_rep _).symm)).le.trans h
  · apply (inv_mul_le_iff₀ hr).mpr
    refine (f.norm_le (mul_nonneg hr.le (modulus_nonneg g hr.le))).mpr fun z => ?_
    rw [hf]
    exact diff_le_modulus hM hr _ _ (by simpa [Metric.mem_closedBall] using z.property.2)

theorem modulus_attained {g : Field} (hp : Periodic3 g) (hc : Continuous g)
    {r : ℝ} (hr : 0 < r) : ∃ q v : E, ‖v‖ ≤ r ∧ modulus g r = r⁻¹ * ‖secondDiff g q v‖ := by
  have hx : Continuous (fun z : Domain r => z.val.1) := continuous_fst.comp continuous_subtype_val
  have hv : Continuous (fun z : Domain r => z.val.2) := continuous_snd.comp continuous_subtype_val
  let f : C(Domain r,E) := ⟨fun z => secondDiff g z.val.1 z.val.2,
    ((hc.comp (hx.add hv)).add (hc.comp (hx.sub hv))).sub ((continuous_const (y := (2:ℝ))).smul (hc.comp hx))⟩
  have hn : (univ : Set (Domain r)).Nonempty :=
    ⟨⟨(rep 0,0),rep_mem _,by simpa [Metric.mem_closedBall] using hr.le⟩,mem_univ _⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn hn f.continuous.norm.continuousOn
  have he : ‖f‖ = ‖f z‖ :=
    le_antisymm ((f.norm_le (norm_nonneg _)).mpr (fun _ => hz (mem_univ _))) (f.norm_coe_le_norm z)
  exact ⟨_,_,by simpa [Metric.mem_closedBall] using z.property.2,
    (modulus_eq_norm hp hc hr (f := f) (fun _ => rfl)).trans (congrArg (r⁻¹ * ·) he)⟩

end ColdSheet.Three.Density
