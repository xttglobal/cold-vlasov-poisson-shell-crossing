/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Compact
import ColdSheet.Three.Before.Time

/-! # Closing a uniform deformation estimate

The first equality with the threshold occurs at a label in a compact
fundamental cube. This avoids differentiating a maximum over the labels.
-/
noncomputable section
open Set
namespace ColdSheet.Three.Density

theorem uniform_bootstrap {a b c : ℝ} {f : ℝ → E → ℝ}
    (hcont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ cube))
    (h₀ : ∀ q ∈ cube, f a q < c)
    (hstep : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ∀ q ∈ cube, f u q ≤ c) → ∀ q ∈ cube, f t q < c) :
    ∀ t ∈ Icc a b, ∀ q ∈ cube, f t q < c := by
  have cross (t : ℝ) (ht : t ∈ Icc a b) (q : E) (hq : q ∈ cube) (hc : c ≤ f t q) :
      ∃ s ∈ Icc a t, f s q = c := by
    have h : ContinuousOn (fun s => f s q) (Icc a t) :=
      hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs =>
        ⟨⟨hs.1, hs.2.trans ht.2⟩, hq⟩)
    exact intermediate_value_Icc ht.1 h ⟨(h₀ q hq).le,hc⟩
  intro t ht q hq
  by_contra! h
  obtain ⟨s,hs,hsc⟩ := cross t ht q hq h
  let D := Icc a b ×ˢ cube
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_cube)
  let Z := (D.restrict (Function.uncurry f)) ⁻¹' {c}
  have hZ : IsCompact Z := (isClosed_singleton.preimage hcont.restrict).isCompact
  have hne : Z.Nonempty := ⟨⟨(s,q),⟨⟨hs.1,hs.2.trans ht.2⟩,hq⟩⟩,hsc⟩
  obtain ⟨z,hz,hmin⟩ := hZ.exists_isMinOn hne (f := fun z : D => z.val.1)
    (continuous_fst.comp continuous_subtype_val).continuousOn
  have hz' : f z.val.1 z.val.2 = c := hz
  refine (hstep z.val.1 z.property.1 ?_ z.val.2 z.property.2).ne hz'
  intro u hu p hp
  by_contra! hle
  obtain ⟨v,hv,he⟩ := cross u ⟨hu.1,hu.2.trans z.property.1.2⟩ p hp hle.le
  have hzu : z.val.1 ≤ v :=
    hmin (a := (⟨(v,p),⟨⟨hv.1,(hv.2.trans hu.2).trans z.property.1.2⟩,hp⟩⟩ : D)) he
  have hvu : v = u := hv.2.antisymm (hu.2.trans hzu)
  exact hle.ne (hvu ▸ he.symm)

theorem deformation_bootstrap {K : Field} {φ : Potential} {Y : Sheet} {T a ε : ℝ}
    (hY : Classical K φ Y (Ico 0 T)) (ha : 0 ≤ a) (he : 0 < ε)
    (hstep : ∀ t ∈ Ico a T,
      (∀ u ∈ Icc a t, ∀ q, ‖A Y u q - A Y a q‖ ≤ ε) →
        ∀ q, ‖A Y t q - A Y a q‖ < ε) :
    ∀ t ∈ Ico a T, ∀ q, ‖A Y t q - A Y a q‖ < ε := by
  intro t ht
  let f := fun s q => ‖A Y s q - A Y a q‖
  have hp (u : ℝ) (hu : u ∈ Icc a t) : Periodic3 (A Y u) :=
    lift_derivative (hY.1.2.1 u ⟨ha.trans hu.1,hu.2.trans_lt ht.2⟩).1
  have hrep (u : ℝ) (hu : u ∈ Icc a t) (q : E) : f u q = f u (rep (proj q)) := by
    unfold f
    rw [hp u hu q _ (proj_rep _).symm, hp a (left_mem_Icc.mpr ht.1) q _ (proj_rep _).symm]
  have hcont : ContinuousOn (Function.uncurry f) (Icc a t ×ˢ cube) := by
    have h₁ := hY.1.continuous_A.mono
      (show Icc a t ×ˢ cube ⊆ Ico 0 T ×ˢ univ from
        fun z hz => ⟨⟨ha.trans hz.1.1,hz.1.2.trans_lt ht.2⟩,mem_univ _⟩)
    have h₂ : ContinuousOn (fun z : ℝ × E => A Y a z.2) (Icc a t ×ˢ cube) :=
      hY.1.continuous_A.comp (continuousOn_const.prodMk continuousOn_snd)
        (fun _ _ => ⟨⟨ha,ht.1.trans_lt ht.2⟩,mem_univ _⟩)
    exact (h₁.sub h₂).norm
  have h₀ : ∀ q ∈ cube, f a q < ε := by intro q _; simpa [f] using he
  have hs (u : ℝ) (hu : u ∈ Icc a t) (h : ∀ v ∈ Icc a u, ∀ q ∈ cube, f v q ≤ ε) :
      ∀ q ∈ cube, f u q < ε := by
    have hv : ∀ v ∈ Icc a u, ∀ q, f v q ≤ ε := by
      intro v hv q
      rw [hrep v ⟨hv.1,hv.2.trans hu.2⟩]
      exact h v hv _ (rep_mem _)
    exact fun q _ => hstep u ⟨hu.1,hu.2.trans_lt ht.2⟩ hv q
  intro q
  change f t q < ε
  rw [hrep t (right_mem_Icc.mpr ht.1)]
  exact uniform_bootstrap hcont h₀ hs t (right_mem_Icc.mpr ht.1) _ (rep_mem _)

end ColdSheet.Three.Density
