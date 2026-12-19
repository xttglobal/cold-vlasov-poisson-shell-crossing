/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A second-order barrier for a compact set of trajectories

Only interior derivatives are needed. Two applications of the mean value
inequality at the first contact absorb a logarithmic force coefficient
against the square of the exponential rate. -/
noncomputable section
open Set Function
namespace ColdSheet.Three.Early
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T ε L : ℝ}

theorem fence {f : ℝ → G} {b : ℝ → ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (h0 : ‖f 0‖ ≤ b 0/4) (hb : Continuous b)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v c, HasDerivAt f v t ∧ HasDerivAt b c t ∧ ‖v‖ ≤ c) :
    ‖f T‖ ≤ b T - b 0/2 := by
  obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℝ (f T)
  change g (f T) = ‖f T‖ at he
  let u (s) := b s - g (f s)
  have hu (t) (ht : t ∈ interior (Icc 0 T)) : DifferentiableAt ℝ u t ∧ 0 ≤ deriv u t := by
    rw [interior_Icc] at ht
    obtain ⟨v,c,hv,hc,h⟩ := hd t ht
    have hdu : HasDerivAt u (c-g v) t := hc.sub (g.hasFDerivAt.comp_hasDerivAt t hv)
    refine ⟨hdu.differentiableAt,hdu.deriv.symm ▸ sub_nonneg.mpr ?_⟩
    exact (le_abs_self _).trans ((g.le_opNorm v).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hg).trans h))
  have hmono : MonotoneOn u (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (hb.continuousOn.sub (g.continuous.comp_continuousOn hf))
    (fun t ht => (hu t ht).1.differentiableWithinAt) (fun t ht => (hu t ht).2)
  have hm := hmono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [u,he] at hm
  have hi : g (f 0) ≤ ‖f 0‖ := (le_abs_self _).trans
    ((g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg))
  linarith only [hi,hm,h0,norm_nonneg (f 0)]

def major (ε L t : ℝ) := ε * Real.exp (L*t)
lemma major_deriv (ε L t : ℝ) : HasDerivAt (major ε L) (L * major ε L t) t := by
  convert (((hasDerivAt_id' t).const_mul L).exp.const_mul ε) using 1 <;> try rfl
  unfold major
  ring

variable {ι : Type*} [TopologicalSpace ι] [T2Space ι] {S : Set ι}
    {x v f : ℝ → ι → G}

theorem barrier (hε : 0 < ε) (hL : 0 < L) (hS : IsCompact S)
    (hx : ContinuousOn (uncurry x) (Icc 0 T ×ˢ S))
    (hv : ∀ i ∈ S, ContinuousOn (fun t => v t i) (Icc 0 T))
    (h0 : ∀ i ∈ S, ‖x 0 i‖ ≤ ε/4 ∧ ‖v 0 i‖ ≤ L*ε/4)
    (hd : ∀ t ∈ Ioo 0 T, ∀ i ∈ S, HasDerivAt (fun s => x s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (f t i) t)
    (hf : ∀ t ∈ Ioo 0 T, (∀ i ∈ S, ‖x t i‖ ≤ major ε L t) →
      ∀ i ∈ S, ‖f t i‖ ≤ L^2 * major ε L t) :
    ∀ t ∈ Icc 0 T, ∀ i ∈ S, ‖x t i‖ ≤ major ε L t ∧ ‖v t i‖ ≤ L * major ε L t := by
  have hc : Continuous (major ε L) := continuous_iff_continuousAt.mpr fun t =>
    (major_deriv ε L t).continuousAt
  have step (t) (ht : t ∈ Icc 0 T) (hh : ∀ s ∈ Ioo 0 t, ∀ i ∈ S, ‖x s i‖ ≤ major ε L s)
      (i) (hi : i ∈ S) : ‖v t i‖ ≤ L * major ε L t := by
    have h := fence (f := fun s => v s i) ht.1 ((hv i hi).mono (Icc_subset_Icc_right ht.2))
      (b := fun s => L * major ε L s) (by simpa [major] using (h0 i hi).2) (continuous_const.mul hc) (by
        intro s hs
        have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
        refine ⟨_,_,(hd s hs' i hi).2,(major_deriv ε L s).const_mul L,?_⟩
        rw [← mul_assoc,← sq]
        exact hf s hs' (hh s hs) i hi)
    exact h.trans (sub_le_self _ (by unfold major; positivity))
  have hall : ∀ t ∈ Icc 0 T, ∀ i ∈ S, ‖x t i‖ < major ε L t := by
    by_contra! h
    obtain ⟨t,ht,i,hi,hh⟩ := h
    let A := Icc 0 T ×ˢ S
    let U := {p ∈ A | major ε L p.1 ≤ ‖uncurry x p‖}
    have hA : IsCompact A := isCompact_Icc.prod hS
    have hU : IsCompact U := hA.of_isClosed_subset
      (hA.isClosed.isClosed_le (hc.comp continuous_fst).continuousOn hx.norm) (sep_subset _ _)
    obtain ⟨⟨r,j⟩,⟨⟨hr,hj⟩,hbad⟩,hmin⟩ := hU.exists_isMinOn
      ⟨(t,i),⟨ht,hi⟩,hh⟩ continuous_fst.continuousOn
    have hlt (s) (hs : s ∈ Ioo 0 r) (l) (hl : l ∈ S) : ‖x s l‖ ≤ major ε L s :=
      le_of_not_gt fun hsl => hs.2.not_ge
        (hmin (a := (s,l)) ⟨⟨⟨hs.1.le,hs.2.le.trans hr.2⟩,hl⟩,hsl.le⟩)
    have hc' : ContinuousOn (fun s => x s j) (Icc 0 r) :=
      hx.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨⟨h.1,h.2.trans hr.2⟩,hj⟩)
    have hgood := fence hr.1 hc' (b := major ε L) (by simpa [major] using (h0 j hj).1) hc (by
      intro s hs
      have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le hr.2⟩
      exact ⟨_,_,(hd s hs' j hj).1,major_deriv ε L s,
        step s (Ioo_subset_Icc_self hs') (fun u hu => hlt u ⟨hu.1,hu.2.trans hs.2⟩) j hj⟩)
    exact (not_lt_of_ge hbad) (hgood.trans_lt (sub_lt_self _ (by unfold major; positivity)))
  exact fun t ht i hi => ⟨(hall t ht i hi).le, step t ht (fun s hs j hj =>
    (hall s ⟨hs.1.le,hs.2.le.trans ht.2⟩ j hj).le) i hi⟩

end ColdSheet.Three.Early
