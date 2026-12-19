/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Rank2.Label

/-! # Forward propagation of a small determinant

For the full limit of the minimum we only need θ' ≤ 1. A bounded
exponential factor works on the finite time interval. -/

noncomputable section
open Real Set Filter ColdSheet.Rank2
open scoped Topology
namespace ColdSheet.Three

variable {A V H : ℝ → M3} {T : ℝ}

lemma expansion_bound (h : LabelFlow A V H T) {Θ : ℝ} (hΘ : (V 0).trace ≤ Θ)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (LabelFlow.S A V t).trace ≤ Θ + T := by
  have hs : Icc 0 t ⊆ Ico 0 T := fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩
  have hs' : Ioo 0 t ⊆ Ioo 0 T := fun _ hu => ⟨hu.1,hu.2.trans ht.2⟩
  have hl := le_of_deriv_nonpos (f := fun s => (LabelFlow.S A V s).trace - s)
    (f' := fun s => 1 - 1 / (A s).det - LabelFlow.sq (LabelFlow.S A V s) - 1)
    ht.1 ((h.contS.trace.mono hs).sub continuousOn_id)
    (fun s hu => (h.deriv_theta (hs' hu)).sub (hasDerivAt_id' s)) (by
      intro s hu
      have hpos := one_div_pos.mpr (h.pos s (hs (Ioo_subset_Icc_self hu)))
      have hsq : 0 ≤ LabelFlow.sq (LabelFlow.S A V s) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact sub_nonpos.mpr ((sub_le_self _ hsq).trans (sub_le_self _ hpos.le)))
  have h0 : LabelFlow.S A V 0 = V 0 := by simp [LabelFlow.S, h.init]
  rw [h0, sub_zero] at hl
  exact (sub_le_iff_le_add.mp (hl.trans hΘ)).trans (add_le_add_right ht.2.le Θ)

lemma propagate_det (h : LabelFlow A V H T) {Θ : ℝ} (hΘ : (V 0).trace ≤ Θ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) :
    (A t).det ≤ (A s).det * exp (|Θ + T| * T) := by
  let C := |Θ + T|
  have hI : Icc s t ⊆ Ico 0 T := fun _ hu => ⟨hs.trans hu.1,hu.2.trans_lt ht⟩
  have hI' : Ioo s t ⊆ Ioo 0 T := fun _ hu => ⟨hs.trans_lt hu.1,hu.2.trans ht⟩
  have hpos := fun u hu => h.pos u (hI hu)
  have hl := le_of_deriv_nonpos (f := fun u => log (A u).det - C*u)
    (f' := fun u => (LabelFlow.S A V u).trace - C) hst
    (((h.contA.det.mono hI).log fun u hu => (hpos u hu).ne').sub
      (continuousOn_const.mul continuousOn_id))
    (by
      intro u hu
      have hn := (hpos u (Ioo_subset_Icc_self hu)).ne'
      refine (((h.deriv_det (hI' hu)).log hn).sub
        ((hasDerivAt_id' u).const_mul C)).congr_deriv ?_
      rw [mul_one, mul_div_cancel_left₀ _ hn])
    (fun u hu => sub_nonpos.mpr ((expansion_bound h hΘ (hI (Ioo_subset_Icc_self hu))).trans
      (le_abs_self _)))
  have hm : log (A t).det ≤ log (A s).det + C*T := by
    exact (sub_le_iff_le_add.mp hl).trans (add_le_add
      (sub_le_self _ (mul_nonneg (abs_nonneg _) hs))
      (mul_le_mul_of_nonneg_left ht.le (abs_nonneg _)))
  have he := exp_le_exp.mpr hm
  rw [exp_log (h.pos t ⟨hs.trans hst,ht⟩), exp_add, exp_log (h.pos s ⟨hs,hst.trans_lt ht⟩)] at he
  exact he

/-- No uniform positive lower bound implies the full one-sided limit.
The label at a small value may depend on the threshold. -/
theorem min_det_tendsto {ι : Type*} [Nonempty ι] {A V H : ι → ℝ → M3}
    (h : ∀ q, LabelFlow (A q) (V q) (H q) T)
    (hT : 0 < T) {Θ : ℝ} (hΘ : ∀ q, (V q 0).trace ≤ Θ)
    (hlow : ¬ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ q, c ≤ (A q t).det) :
    Tendsto (fun t => ⨅ q, (A q t).det) (𝓝[<] T) (𝓝 0) := by
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT), self_mem_nhdsWithin]
      with t ht ht' using ⟨le_of_lt ht,ht'⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hev] with t ht using ha.trans_le (le_ciInf fun q => ((h q).pos t ht).le)
  · let d := exp (|Θ + T| * T)
    have hd : 0 < d := exp_pos _
    push Not at hlow
    obtain ⟨s,hs,q,hq⟩ := hlow (b / d) (div_pos hb hd)
    filter_upwards [hev, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2)] with t ht hst
    have hbdd : BddBelow (range (fun q => (A q t).det)) :=
      ⟨0, by rintro _ ⟨p,rfl⟩; exact ((h p).pos t ht).le⟩
    exact (ciInf_le hbdd q).trans_lt
      ((propagate_det (h q) (hΘ q) hs.1 (le_of_lt hst) ht.2).trans_lt
        ((lt_div_iff₀ hd).mp hq))

end ColdSheet.Three
