/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Continuity
import ColdSheet.Three.Density.Bootstrap

/-! # The first time the contrast reaches a prescribed value -/
noncomputable section
open Set Filter
open scoped ContDiff
namespace ColdSheet.Three.Density
variable {W : ℝ → Field} {T t₀ d : ℝ} {i : Fin 3}

lemma contrast_time (hT : t₀ ∈ Ico 0 T) (hd : d ∈ Ioc (0:ℝ) 1)
    (hc : ContinuousOn (Function.uncurry W) (Ico 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ico 0 T, Periodic3 (W t)) (h0 : ∀ q, W 0 q i = 0)
    (h₁ : ∃ q, 1 ≤ W t₀ q i) :
    ∃ a ∈ Ioc (0:ℝ) t₀, (∃ q, W a q i = d) ∧
      ∀ s ∈ Ico 0 a, ∀ q, W s q i < d := by
  let f := fun z : ℝ × E => W z.1 z.2 i
  have hs : Icc 0 t₀ ⊆ Ico 0 T := Icc_subset_Ico_right hT.2
  have hf : ContinuousOn f (Icc 0 t₀ ×ˢ cube) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn
      (hc.mono (prod_mono hs (subset_univ _)))
  have cross (t) (ht : t ∈ Icc 0 t₀) (q) (hq : q ∈ cube) (hh : d ≤ W t q i) :
      ∃ s ∈ Icc 0 t, W s q i = d := by
    have hcont : ContinuousOn (fun s => W s q i) (Icc 0 t) :=
      hf.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ h => ⟨⟨h.1,h.2.trans ht.2⟩,hq⟩)
    exact intermediate_value_Icc ht.1 hcont ⟨(h0 q).le.trans hd.1.le,hh⟩
  let D := Icc 0 t₀ ×ˢ cube
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_cube)
  let Z := (D.restrict f) ⁻¹' {d}
  have hZ : IsCompact Z := (isClosed_singleton.preimage hf.restrict).isCompact
  obtain ⟨q,hq⟩ := h₁
  let q₀ := rep (proj q)
  rw [hp t₀ hT q q₀ (proj_rep _).symm] at hq
  obtain ⟨s,hs',he⟩ := cross t₀ (right_mem_Icc.mpr hT.1) q₀ (rep_mem _) (hd.2.trans hq)
  have hne : Z.Nonempty := ⟨⟨(s,q₀),⟨hs',rep_mem _⟩⟩,he⟩
  obtain ⟨z,hz,hmin⟩ := hZ.exists_isMinOn hne (f := fun z : D => z.val.1)
    (continuous_fst.comp continuous_subtype_val).continuousOn
  have he' : W z.val.1 z.val.2 i = d := hz
  have hpos : 0 < z.val.1 := lt_of_le_of_ne z.property.1.1 (by
    intro h; rw [← h,h0] at he'; exact hd.1.ne he')
  refine ⟨z.val.1,⟨hpos,z.property.1.2⟩,⟨_,he'⟩,?_⟩
  intro u hu r
  have hu' : u ∈ Icc 0 t₀ := ⟨hu.1,hu.2.le.trans z.property.1.2⟩
  rw [hp u (hs hu') r (rep (proj r)) (proj_rep _).symm]
  by_contra! hge
  obtain ⟨v,hv,hv'⟩ := cross u hu' _ (rep_mem _) hge
  have hle : z.val.1 ≤ v := hmin (a := (⟨(v,rep (proj r)),
    ⟨⟨hv.1,hv.2.trans hu'.2⟩,rep_mem _⟩⟩ : D)) hv'
  exact hu.2.not_ge (hle.trans hv.2)

lemma amplitude_bounds (hT : t₀ < T)
    (hc : ContDiffOn ℝ ∞ (Function.uncurry W) (Ico 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ico 0 T, Periodic3 (W t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc 0 t₀, (∀ q, ‖W s q‖ ≤ C) ∧
      ∀ p q, |W s p i - W s q i| ≤ C*‖p-q‖ := by
  have hs : Icc 0 t₀ ⊆ Ico 0 T := Icc_subset_Ico_right hT
  have hsub := prod_mono hs (subset_univ cube)
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    (hc.continuousOn.mono hsub)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_cube).exists_bound_of_continuousOn
    ((smooth_label_derivative hc).continuousOn.mono hsub)
  let C := max 1 (max A B)
  refine ⟨C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro s ht
  have hper := hp s (hs ht)
  have hbound (q : E) : ‖fderiv ℝ (W s) q‖ ≤ C := by
    rw [hper.derivative q (rep (proj q)) (proj_rep _).symm]
    exact (hB (s,rep (proj q)) ⟨ht,rep_mem _⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · intro q
    rw [hper q (rep (proj q)) (proj_rep _).symm]
    exact (hA (s,rep (proj q)) ⟨ht,rep_mem _⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro p q
  have hd := (slice_smooth hc (hs ht)).differentiable (by simp)
  exact (PiLp.norm_apply_le (W s p-W s q) i).trans
    ((convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd x) (fun x _ => hbound x) (mem_univ q) (mem_univ p))

end ColdSheet.Three.Density
