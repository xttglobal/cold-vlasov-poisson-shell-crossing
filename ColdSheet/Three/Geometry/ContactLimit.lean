/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Contact

/-! # Annihilation of the contact for a directional deformation -/
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology InnerProductSpace
namespace ColdSheet.Three.Geometry

variable {K : Field} {φ : Potential} {X Y : Sheet} {w : Window} {τ t s σ : ℝ}

lemma contact_eq {L : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0)
    {n : E} (hn : ‖n‖ = 1) (h : ∀ v, ⟪n,L v⟫_ℝ = 0) :
    contact L = rankOne ℝ n n := by
  let D : Mat := rankOne ℝ n n
  have hd : D = dualOp D := (adjoint_rankOne (𝕜 := ℝ) n n).symm
  have h₁ : D.comp L = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply]
    simp only [D,rankOne_apply,h v,zero_smul,zero_apply]
  have h₂ : tr D = 1 := by
    have he : tr D = ⟪n,n⟫_ℝ := trace_rankOne (𝕜 := ℝ) n n
    rw [he,real_inner_self_eq_norm_sq,hn,one_pow]
  have hh := split_tensor hj hd
  rw [h₁,h₂,← tanOp_eq,map_zero,zero_add,one_smul] at hh
  exact hh.symm

def contactDefect (L M : Mat) := (contact L).comp (M-L)

lemma defect_cont {L : Mat} (hj : jac L = 0 → fderiv ℝ jac L ≠ 0) (M : Mat) (r : ℝ) :
    ContinuousAt (fun z : Mat × Mat × ℝ => ‖contactDefect z.1 z.2.1‖) (L,M,r) := by
  have hg : ContinuousAt recover ((L,M,r) : Mat × Mat × ℝ).1 := (recover_smooth hj).continuousAt
  have hf : ContinuousAt (@Prod.fst Mat (Mat × ℝ)) (L,M,r) := continuousAt_fst
  have hr := hg.comp hf
  exact ((hr.clm_apply continuousAt_const).clm_comp
    (continuousAt_snd.fst.sub continuousAt_fst)).norm

lemma endpoint_rank (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (q : E) :
    jac (A X τ q) = 0 → fderiv ℝ jac (A X τ q) ≠ 0 := by
  obtain ⟨c,hc0,hfall⟩ := endpoint_fall hτ hc hi
  intro e h
  have hh := (hfall q e).trans_lt (neg_neg_of_pos hc0)
  rw [h,zero_apply] at hh
  exact lt_irrefl _ hh

lemma fibre_defect (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    {p q : E} (he : td (X.x τ p) (X.x τ q) = 0) :
    contactDefect (A X τ q) (A X τ p) = 0 := by
  by_cases hp : proj p = proj q
  · have ha : A X τ p = A X τ q := lift_deriv (endpoint_periodic hτ hc hi).1 _ _ hp
    rw [contactDefect,ha,sub_self]
    ext
    simp
  obtain ⟨_,_,hf⟩ := fibre hτ hc hi
  obtain ⟨_,_,n,hn,hp',hq,_⟩ := hf p q hp ((td_zero_iff _ _).mp he)
  rw [contactDefect,contact_eq (endpoint_rank hτ hc hi q) hn hq]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,sub_apply,rankOne_apply,inner_sub_right,
    hp' v,hq v,sub_self,zero_smul,zero_apply]

def jets (X : Sheet) (τ : ℝ) (z : E × E) :=
  (A X τ z.2,A X τ z.1,td (X.x τ z.1) (X.x τ z.2))

lemma defect_near (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hσ : 0 < σ) : ∃ δ : ℝ, 0 < δ ∧ ∀ p q L M,
      ‖L - A X τ q‖ ≤ δ → ‖M - A X τ p‖ ≤ δ → td (X.x τ p) (X.x τ q) ≤ δ →
      ‖contactDefect L M‖ ≤ σ := by
  let S := jets X τ '' (cube ×ˢ cube)
  let U := {z : Mat × Mat × ℝ | 0 < z.2.2 ∨ ‖contactDefect z.1 z.2.1‖ < σ}
  have hA := (endpoint_continuous hτ hi).1
  have hx := hi.2.2.1.continuous
  have htd : Continuous (fun z : E × E => td (X.x τ z.1) (X.x τ z.2)) :=
    continuousOn_univ.mp (cont_td (hx.comp continuous_fst).continuousOn
      (hx.comp continuous_snd).continuousOn)
  have hg : Continuous (jets X τ) := (hA.comp continuous_snd).prodMk
    ((hA.comp continuous_fst).prodMk htd)
  have hcomp : IsCompact S := (isCompact_cube.prod isCompact_cube).image hg
  have hs : S ⊆ interior U := by
    rintro _ ⟨⟨p,q⟩,_,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    rcases eq_or_lt_of_le (td_nonneg (X.x τ p) (X.x τ q)) with he|he
    · have hlt : ‖contactDefect (A X τ q) (A X τ p)‖ < σ := by
        rw [fibre_defect hτ hc hi he.symm,norm_zero]
        exact hσ
      exact ((defect_cont (endpoint_rank hτ hc hi q) (A X τ p) (td (X.x τ p) (X.x τ q))).eventually
        (gt_mem_nhds hlt)).mono fun z hz => Or.inr hz
    · have hcont : Continuous (fun z : Mat × Mat × ℝ => z.2.2) := continuous_snd.snd
      exact ((hcont.tendsto (jets X τ (p,q))).eventually (lt_mem_nhds he)).mono
        fun z hz => Or.inl hz
  obtain ⟨δ,hδ,hsub⟩ := hcomp.exists_cthickening_subset_open isOpen_interior hs
  refine ⟨δ,hδ,?_⟩
  intro p q L M hL hM he
  have hl := (endpoint_periodic hτ hc hi).1
  have heq (u : E) : A X τ (rep (proj u)) = A X τ u := lift_deriv hl _ _ (proj_rep _)
  have hm : jets X τ (p,q) ∈ S := by
    refine ⟨(rep (proj p),rep (proj q)),⟨rep_mem _,rep_mem _⟩,?_⟩
    simp only [jets,heq,td,lift_td_eq hl (proj_rep _)]
  have hdist : dist (L,M,(0:ℝ)) (jets X τ (p,q)) ≤ δ := by
    simp only [jets,Prod.dist_eq,max_le_iff]
    simp only [dist_eq_norm,zero_sub,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg (td_nonneg _ _)]
    exact ⟨hL,hM,he⟩
  have hmem : (L,M,(0:ℝ)) ∈ U := interior_subset (hsub (mem_cthickening_of_dist_le _ _ _ _ hm hdist))
  exact (hmem.resolve_left (lt_irrefl _)).le

lemma contact_small (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hσ : 0 < σ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ →
      w.C₀*w.h ≤ δ → MapClass X Y w t → ∀ s ∈ w.interval t, ∀ p q,
      td (Y.x s q) (Y.x s p) ≤ δ → ‖contactDefect (A Y s q) (A Y s p)‖ ≤ σ := by
  obtain ⟨δ,hδ,hdef⟩ := defect_near hτ hc hi hσ
  refine ⟨δ/3,by positivity,?_⟩
  intro w Y t hw hsm hy s hs p q he
  have h (u) := (class_close hτ hc hi hw hy hs u).trans hsm
  have ha (u) : ‖A Y s u - A X τ u‖ ≤ δ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((h u).trans (by linarith only [hδ]))
  have hx (u) : td (Y.x s u) (X.x τ u) ≤ δ/3 :=
    (td_le_norm_sub _ _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (h u))
  refine hdef p q _ _ (ha q) (ha p) ?_
  rw [td_comm]
  refine (td_triangle _ (Y.x s q) _).trans ?_
  rw [td_comm (X.x τ q)]
  linarith only [hx q,hx p,he,td_triangle (Y.x s q) (Y.x s p) (X.x τ p)]

end ColdSheet.Three.Geometry
