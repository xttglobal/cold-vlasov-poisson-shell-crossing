/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Split
import ColdSheet.Three.Density.Spectrum

/-! # Uniform reconstruction on a rank-two slab -/
noncomputable section
open Set Metric Filter InnerProductSpace NormedSpace Module
open scoped InnerProductSpace Topology
namespace ColdSheet.Three.BeforeTime
open Geometry

lemma samples_rank {L : Mat} (h : 0 < σ₂ L) : Function.Injective (samples L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hd
  change (D.comp L,D-dualOp D,tr D) = ((0 : Mat), (0 : Mat), (0:ℝ)) at hd
  obtain ⟨hD,hs,ht⟩ : D.comp L = 0 ∧ D = dualOp D ∧ tr D = 0 := by
    simpa only [Prod.mk.injEq,sub_eq_zero] using hd
  have hinner (x y : E) : ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ := by
    calc
      _ = ⟪dualOp D x,y⟫_ℝ := congrArg (fun T : Mat => ⟪T x,y⟫_ℝ) hs
      _ = _ := ContinuousLinearMap.adjoint_inner_left _ _ _
  by_contra hne
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hne
  change D v ≠ 0 at hv
  let U := LinearMap.range L.toLinearMap
  have hU : 1 < finrank ℝ U := L.toLinearMap.singularValues_pos_iff_lt_finrank_range.mp h
  have hm (p) : D p ∈ Uᗮ := by
    rintro _ ⟨x,rfl⟩
    change ⟪L x,D p⟫_ℝ = 0
    rw [← hinner,← ContinuousLinearMap.comp_apply,hD]
    simp
  let n := NormedSpace.normalize (D v)
  have hn : ‖n‖ = 1 := norm_normalize hv
  have hnm : n ∈ Uᗮ := Submodule.smul_mem _ _ (hm v)
  have hn' : (⟨n,hnm⟩ : Uᗮ) ≠ 0 := by
    intro hz
    have hz' : n = 0 := congrArg Subtype.val hz
    simp [hz'] at hn
  have hdim : finrank ℝ Uᗮ = 1 := by
    have hsum := U.finrank_add_finrank_orthogonal
    rw [show finrank ℝ E = 3 by simp [E]] at hsum
    letI : Nontrivial Uᗮ := ⟨⟨_,_,hn'⟩⟩
    have hp : 0 < finrank ℝ Uᗮ := Module.finrank_pos
    omega
  have hproj (p) : ⟪n,D p⟫_ℝ • n = D p := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hn').mp hdim ⟨D p,hm p⟩
    have he : c • n = D p := congrArg Subtype.val hc
    rw [← he,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  have he : D = rankOne ℝ n (D n) := by
    ext p
    rw [rankOne_apply,hinner,hproj]
  have ht' : ⟪D n,n⟫_ℝ = 0 := by
    rw [he] at ht
    exact (trace_rankOne (𝕜 := ℝ) n (D n)).symm.trans ht
  have hDn : D n = 0 := (hproj n).symm.trans (by rw [← hinner,ht',zero_smul])
  exact hne (by rw [he,hDn,map_zero])

theorem recover_rank {m : ℝ} (hm : 0 < m) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ L : Mat, ‖L‖ ≤ M → m ≤ σ₂ L →
      ‖recover L‖ ≤ R ∧ ∀ N : Mat, ‖N‖ ≤ M → m ≤ σ₂ N →
        ‖recover L - recover N‖ ≤ R * ‖L-N‖ := by
  let S := closedBall (0:Mat) M ∩ {L | m ≤ σ₂ L}
  have hc : Continuous σ₂ := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro x y
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
    exact Density.sigma_lipschitz _ _
  have hs : IsCompact S := (isCompact_closedBall (0:Mat) M).inter_right
    (isClosed_le continuous_const hc)
  have hlip : LocallyLipschitzOn S recover := by
    intro L hL
    have h : ContDiffAt ℝ 1 recover L :=
      (resolve_smooth (samples_rank (hm.trans_le hL.2))).comp L samples_smooth.contDiffAt
    obtain ⟨C,T,hT,h'⟩ := h.exists_lipschitzOnWith
    exact ⟨C,T,mem_nhdsWithin_of_mem_nhds hT,h'⟩
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hlip.continuousOn
  obtain ⟨N,hN⟩ := hlip.exists_lipschitzOnWith_of_compact hs
  have he (L : Mat) (h : ‖L‖ ≤ M) (h' : m ≤ σ₂ L) : L ∈ S :=
    ⟨by rwa [mem_closedBall,dist_zero_right],h'⟩
  refine ⟨max B (N+1),lt_max_of_lt_right (by positivity),fun L h h' =>
    ⟨(hB _ (he _ h h')).trans (le_max_left _ _),fun V hv hv' => ?_⟩⟩
  have hd := hN.dist_le_mul _ (he _ h h') _ (he _ hv hv')
  rw [dist_eq_norm,dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (norm_nonneg _))

end ColdSheet.Three.BeforeTime
