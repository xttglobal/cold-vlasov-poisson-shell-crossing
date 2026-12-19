/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A continuation bound for a family of trajectories
The velocity bound takes the position supremum outside the integral. A
strict exponential barrier closes the argument without differentiating
a supremum or asking the trajectories to be continuous in their labels. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Sheet

def barrier (a L t : ℝ) := 2*a * Real.exp ((1+L)*t)

variable {a L T t r : ℝ}

lemma barrier_mono (ha : 0 ≤ a) (hL : 0 ≤ L) : Monotone (barrier a L) := by
  intro r t hrt
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrt (by positivity))) (by positivity)

private lemma barrier_deriv (a L t : ℝ) :
    HasDerivAt (fun x => barrier a L x - a) ((1+L) * barrier a L t) t := by
  have h := (((hasDerivAt_id' t).const_mul (1+L)).exp.const_mul (2*a)).sub_const a
  convert h using 1 <;> try rfl
  unfold barrier
  ring

variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set ι} {x v : ι → ℝ → H}

theorem barrier_bound (ha : 0 < a) (hL : 0 ≤ L)
    (hi : ∀ q ∈ S, ‖x q 0‖ ≤ a)
    (hd : ∀ q ∈ S, ∀ t ∈ Icc 0 T, HasDerivWithinAt (x q) (v q t) (Icc 0 T) t)
    (hl : ∃ M : ℝ, ∀ q ∈ S, ∀ r ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖x q t - x q r‖ ≤ M * |t-r|)
    (hv : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ q ∈ S, ‖x q s‖ ≤ barrier a L s) →
      ∀ q ∈ S, ‖v q t‖ ≤ a + L * barrier a L t) :
    ∀ t ∈ Icc 0 T, ∀ q ∈ S, ‖x q t‖ + ‖v q t‖ ≤ barrier a L (T+1) := by
  let G := {t | ∀ q ∈ S, ‖x q t‖ ≤ barrier a L t}
  have hmono := barrier_mono ha.le hL
  have hb {t : ℝ} (ht : 0 ≤ t) : a ≤ barrier a L t := by
    apply le_trans _ (hmono ht)
    simp [barrier,two_mul,ha.le]
  have hc (q : ι) (hq : q ∈ S) : ContinuousOn (x q) (Icc 0 T) :=
    fun z hz => (hd q hq z hz).continuousWithinAt
  have hg : IsClosed (G ∩ Icc 0 T) := by
    have he : G ∩ Icc 0 T = Icc 0 T ∩
        ⋂ q, ⋂ _ : q ∈ S, {t ∈ Icc 0 T | ‖x q t‖ ≤ barrier a L t} := by
      ext t
      simp only [G,mem_inter_iff,mem_setOf_eq,mem_iInter]
      exact ⟨fun h => ⟨h.2, fun q hq => ⟨h.2,h.1 q hq⟩⟩,
        fun h => ⟨fun q hq => (h.2 q hq).2, h.1⟩⟩
    rw [he]
    exact isClosed_Icc.inter (isClosed_iInter fun q => isClosed_iInter fun hq =>
      isClosed_Icc.isClosed_le (hc q hq).norm (by unfold barrier; fun_prop))
  have hall : Icc 0 T ⊆ G := by
    refine hg.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (fun q hq => (hi q hq).trans (hb le_rfl)) ?_
    intro r hr hrG
    have hrr : r ∈ Icc 0 T := Ico_subset_Icc_self hr
    have hgap (q : ι) (hq : q ∈ S) : ‖x q r‖ ≤ barrier a L r - a := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        ((hc q hq).mono (Icc_subset_Icc_right hr.2.le)) (f' := v q) ?_ ?_
        (barrier_deriv a L) ?_ (right_mem_Icc.mpr hr.1)
      · intro z hz
        exact (hd q hq z ⟨hz.1,hz.2.le.trans hr.2.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hz.2) (Icc_subset_Icc hz.1 hr.2.le))
      · simpa [barrier,two_mul] using hi q hq
      · intro z hz
        rw [add_mul,one_mul]
        exact (hv z ⟨hz.1,hz.2.le.trans hr.2.le⟩
          (fun _ ht => hrG (Icc_subset_Icc_right hz.2.le ht)) q hq).trans
            (add_le_add_left (hb hz.1) _)
    obtain ⟨M,hM⟩ := hl
    have hsmall : ∀ᶠ t in 𝓝[>] r, M * |t-r| < a := by
      have h : Continuous (fun t => M * |t-r|) := by fun_prop
      exact (h.continuousWithinAt (s := Ioi r) (x := r)).eventually
        (gt_mem_nhds (by simpa using ha : M * |r-r| < a))
    change ∀ᶠ t in 𝓝[>] r, t ∈ G
    filter_upwards [hsmall, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr.2)]
      with t ht hrt htT
    intro q hq
    have hrt' : r ≤ t := le_of_lt hrt
    calc
      _ ≤ ‖x q t - x q r‖ + ‖x q r‖ := norm_le_norm_sub_add _ _
      _ ≤ a + (barrier a L r - a) := add_le_add
        ((hM q hq r hrr t ⟨hr.1.trans hrt',le_of_lt htT⟩).trans ht.le) (hgap q hq)
      _ = barrier a L r := add_sub_cancel _ _
      _ ≤ _ := hmono hrt'
  intro t ht q hq
  have hv' := hv t ht (fun _ hz => hall (Icc_subset_Icc_right ht.2 hz)) q hq
  calc
    _ ≤ barrier a L t + (a + L * barrier a L t) := add_le_add (hall ht q hq) hv'
    _ ≤ ((1+L)+1) * barrier a L t := by linarith [hb ht.1]
    _ ≤ Real.exp (1+L) * barrier a L t := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp _) (ha.le.trans (hb ht.1))
    _ = barrier a L (t+1) := by
      unfold barrier
      rw [mul_add,mul_one,Real.exp_add ((1+L)*t) (1+L)]
      ring
    _ ≤ _ := hmono (by gcongr; exact ht.2)

end ColdSheet.Three.Sheet
