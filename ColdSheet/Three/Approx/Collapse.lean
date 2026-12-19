/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Approx.Floor

/-! # A collapsing vector at a fixed label
Use compactness only in the label and the unit direction. A finite set
of times is handled with a nearly singular deformation at a later time. -/
noncomputable section
open Set Real Filter Metric ColdSheet.Three.Geometry
open scoped Topology
namespace ColdSheet.Three.Approx
variable {φ : Potential} {K : Field} {X : Sheet} {t T α C : ℝ}

lemma small_later (hx : Classical K φ X (Ico 0 T)) (ht : t ∈ Ico 0 T)
    (hn : Tendsto (fun s => ⨅ q, J X s q) (𝓝[<] T) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ Ico t T, ∃ q ∈ cube, ∃ v : E, ‖v‖ = 1 ∧ ‖A X u q v‖ ≤ ε := by
  obtain ⟨D,hD,hd⟩ := inverse_floor
  let R := (ε⁻¹)^2
  have hr : 0 < R := by unfold R; positivity
  let b := (D * R^((3:ℝ)/2))⁻¹
  have hp : 0 < b := by unfold b; positivity
  have hu : ∀ᶠ u in 𝓝[<] T, u ∈ Ico t T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.2),self_mem_nhdsWithin]
      with u ha hb using ⟨le_of_lt ha,hb⟩
  obtain ⟨u,hu,hb⟩ := (hu.and ((tendsto_order.mp hn).2 b hp)).exists
  have hu' : u ∈ Ico 0 T := ⟨ht.1.trans hu.1,hu.2⟩
  by_contra! h
  apply hb.not_ge
  apply le_ciInf
  intro q
  have hlow (v : E) (hv : ‖v‖ = 1) : ε < ‖A X u q v‖ := by
    have hper : Periodic3 (A X u) := lift_deriv (hx.1.2.1 u hu').1
    rw [hper q (rep (proj q)) (proj_rep _).symm]
    exact h u hu _ (rep_mem _) v hv
  have hi : ‖Ring.inverse (A X u q)‖ ≤ √R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _)
    intro w hw
    let v := Ring.inverse (A X u q) w
    have hv : A X u q v = w :=
      congrArg (fun L : Mat => L w) (Ring.mul_inverse_cancel _ (hx.A_unit hu' q))
    have hv' : v ≠ 0 := by
      intro h0
      rw [h0,map_zero] at hv
      rw [← hv,norm_zero] at hw
      exact zero_ne_one hw
    have hn := norm_pos_iff.mpr hv'
    have hl := hlow (‖v‖⁻¹ • v) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
    rw [map_smul,hv,norm_smul,hw,mul_one,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv'))] at hl
    unfold R
    rw [sqrt_sq (inv_pos.mpr he).le]
    exact (lt_inv_comm₀ he (norm_pos_iff.mpr hv')).mp hl |>.le
  have hdet : 1 ≤ J X u q * (D * R^((3:ℝ)/2)) :=
    hd _ R (hx.A_unit hu' q) (hx.2 _ hu' q) hr hi
  unfold b
  rw [← one_div]
  exact (div_le_iff₀ (by positivity)).mpr hdet

theorem collapsing_vector (hx : Classical K φ X (Ico 0 T)) (hT : 0 < T)
    (hn : Tendsto (fun s => ⨅ q, J X s q) (𝓝[<] T) (𝓝 0)) (ha : 0 < α)
    (hosc : ∀ q v, ‖v‖ = 1 → ∀ s ∈ Ico 0 T, ∀ u ∈ Ico s T,
      ‖A X u q v - A X s q v‖ ≤ C*(T-s)^α) :
    ∃ q v, ‖v‖ = 1 ∧ ∀ s ∈ Ico 0 T, ‖A X s q v‖ ≤ (1+C)*(T-s)^α := by
  let D := cube ×ˢ sphere (0:E) 1
  have hc : IsCompact D := isCompact_cube.prod (isCompact_sphere _ _)
  let U := ↥(Ico 0 T)
  let R : U → Set (E × E) := fun s => {z | ‖A X s.val z.1 z.2‖ ≤ (1+C)*(T-s.val)^α}
  have hcl (s : U) : IsClosed (R s) := by
    have h₁ : Continuous (A X s.val) :=
      (slice_smooth hx.1.2.2.1 s.property).continuous_fderiv (by simp)
    exact isClosed_le ((h₁.comp continuous_fst).clm_apply continuous_snd).norm continuous_const
  have hf (L : Finset U) : (D ∩ ⋂ s ∈ L, R s).Nonempty := by
    let z : U := ⟨0,left_mem_Ico.mpr hT⟩
    obtain ⟨t,_,ht⟩ := Finset.exists_max_image (insert z L) (fun s : U => s.val)
      (Finset.insert_nonempty _ _)
    obtain ⟨u,hu,q,hq,v,hv,he⟩ := small_later hx t.property hn
      (rpow_pos_of_pos (sub_pos.mpr t.property.2) α)
    refine ⟨(q,v),⟨hq,mem_sphere.mpr (by simpa using hv)⟩,mem_iInter₂.mpr ?_⟩
    intro s hs
    have hst : s.val ≤ t.val := ht s (Finset.mem_insert_of_mem hs)
    have hl := he.trans (rpow_le_rpow (sub_pos.mpr t.property.2).le
      (sub_le_sub_left hst _) ha.le)
    have h₁ := hosc q v hv s.val s.property u ⟨hst.trans hu.1,hu.2⟩
    rw [norm_sub_rev] at h₁
    change ‖A X s.val q v‖ ≤ _
    rw [add_mul,one_mul,add_comm]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ hl)
  obtain ⟨⟨q,v⟩,hq,hr⟩ := hc.inter_iInter_nonempty R hcl hf
  have hv : ‖v‖ = 1 := by simpa [mem_sphere] using hq.2
  exact ⟨q,v,hv,fun s hs => mem_iInter.mp hr ⟨s,hs⟩⟩

end ColdSheet.Three.Approx
