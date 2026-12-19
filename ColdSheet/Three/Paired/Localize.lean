/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.LocalResult
import ColdSheet.Three.Window.Partition

/-! # Summing local paired transport estimates over the label torus -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry

private lemma product_cutoff {W P : Potential} {p : E} {A Lw : ℝ}
    (hA : 0 < A) (hLw : 0 < Lw) (hP : HolderBound P 1 A) (hP' : ∀ u, ‖P u‖ ≤ A)
    (hW : ∀ u, W u ∈ Icc (0:ℝ) 1)
    (hlip : ∀ u v, 0 < td u p → |W u-W v| ≤ Lw*td u v/td u p) :
    (∀ u, |W u * P u| ≤ Lw*A+A) ∧
    ∀ u v, 0 < td u p → |W u * P u - W v * P v| ≤ (Lw*A+A)*td u v/td u p := by
  have hw (u) : |W u| ≤ 1 := (abs_of_nonneg (hW u).1).trans_le (hW u).2
  have hp (u) : |P u| ≤ A := (Real.norm_eq_abs _).symm.trans_le (hP' u)
  constructor
  · intro u
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw u)).trans
      ((hp u).trans (le_add_of_nonneg_left (mul_pos hLw hA).le))
  intro u v hu
  have hv : |P u - P v| ≤ A * td u v := by
    simpa only [Real.norm_eq_abs,Real.rpow_one] using hP u v
  refine (abs_sub_le (W u * P u) (W v * P u) (W v * P v)).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,add_mul,add_div,mul_right_comm Lw A,
    ← div_mul_eq_mul_div]
  refine add_le_add (mul_le_mul (hlip u v hu) (hp u) (abs_nonneg _) ?_) ?_
  · exact div_nonneg (mul_nonneg hLw.le (td_nonneg _ _)) hu.le
  · refine (mul_le_of_le_one_left (abs_nonneg _) (hw v)).trans (hv.trans ?_)
    exact (le_div_iff₀ hu).mpr (mul_le_of_le_one_right
      (mul_nonneg hA.le (td_nonneg _ _)) (td_le_one _ _))

private lemma edge_integral_mono {χ : Potential} {K : Field} {X Y : Sheet} {w : Window}
    {t ε b B B' d m M : ℝ} {U : ℝ → Field} {f : ℝ → ℝ}
    (hχ : Mollifier χ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B') (hd : 0 < d) (hm : m ≤ M) (p : E) :
    (∫ z, edgeTerm χ ε Y w t f p d m z ∂winMeasure w t) ≤
      ∫ z, edgeTerm χ ε Y w t f p d M z ∂winMeasure w t := by
  refine integral_mono (edge_integrable hχ hε h p d m) (edge_integrable hχ hε h p d M) ?_
  intro z
  by_cases hz : z ∈ edgeRegion w t p d m
  · have hz' : z ∈ edgeRegion w t p d M := le_trans hz (mul_le_mul_of_nonneg_right hm hd.le)
    unfold edgeTerm
    rw [indicator_of_mem hz, indicator_of_mem hz']
  · rw [edgeTerm, indicator_of_notMem hz]
    exact edge_nonneg _ _ _ _ _ _ _ _ _ _

private lemma sum_cutoffs {n : ℕ} {μ : Measure (ℝ × E)} {g : ℝ × E → E}
    {W : Potential} {P : Fin n → Potential} {A B B' G D : ℝ} (C : Fin n → ℝ)
    (hg : Integrable g μ) (hpart : ∀ u, ∑ j, P j u = 1)
    (hcont : ∀ j, Continuous fun u => W u * P j u)
    (hb : ∀ j u, |W u * P j u| ≤ A)
    (h : ∀ j, ‖∫ z, (W z.2 * P j z.2) • g z ∂μ‖ ≤ C j*B*G + C j*(B+B')*D) :
    ‖∫ z, W z.2 • g z ∂μ‖ ≤ (∑ j, C j)*B*G + (∑ j, C j)*(B+B')*D := by
  have hi (j) : Integrable (fun z => (W z.2 * P j z.2) • g z) μ := by
    refine hg.bdd_smul A ((hcont j).comp continuous_snd).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb j z.2)
  have he : (∫ z, W z.2 • g z ∂μ) = ∑ j, ∫ z, (W z.2 * P j z.2) • g z ∂μ := by
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [← Finset.sum_smul,← Finset.mul_sum,hpart,mul_one]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h j

/-- Use one common window size, separation and speed threshold across the finite cover. -/
theorem localize {K : Field} {χ φ : Potential} {X : Sheet} {τ : ℝ}
    (hχ : Mollifier χ) (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hl : LocalPaired K χ X τ) : PairedEstimate K χ X τ := by
  obtain ⟨δ₀,_,hδ₀,_,hrec⟩ := recover_uniform hτ hc hi
  choose R δ L M hR hδ hL hM hlocal using hl
  obtain ⟨n,o,P,A,hA,hpart,hP,hsupp⟩ :=
    Bootstrap.partition R hR (β := 1) ⟨zero_lt_one,le_rfl⟩
  have hn := Finset.nonempty_of_sum_ne_zero ((hpart 0).trans_ne one_ne_zero)
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image (fun j => δ (o j)) hn
  obtain ⟨k,_,hsep⟩ := Finset.univ.exists_max_image (fun j => L (o j)) hn
  obtain ⟨l,_,hmax⟩ := Finset.univ.exists_max_image (fun j => M (o j)) hn
  refine ⟨min δ₀ (δ (o i)),L (o k),M (o l),lt_min hδ₀ (hδ _),hL _,hM _,?_⟩
  intro H Lw V hH hLw hV
  choose C hC hbound using fun j => hlocal (o j) H (Lw*A+A) V hH (add_pos (mul_pos hLw hA) hA) hV
  refine ⟨∑ j, C j,Finset.sum_pos (fun j _ => hC j) hn,?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen hstar hε h p q d hd hb hv hsi hwi W hper hcont hW hs hlip
  have hj := hrec w Y t hw (le_min_iff.mp hsm).1 h.2.2.2.2.1
  have hg := shift_integrable hχ hε h (fun s hs u => ((hj s hs).1 u).1) p q
  have hp (j) := product_cutoff hA hLw (hP j).2.2.1 (hP j).2.2.2 hW hlip
  refine sum_cutoffs C hg hpart (fun j => hcont.mul (hP j).2.1) (fun j => (hp j).1) ?_
  intro j
  have hδj := hmin j (Finset.mem_univ _)
  have hLj := hsep j (Finset.mem_univ _)
  have hMj := hmax j (Finset.mem_univ _)
  have hv' : SpeedBound Y w t p d ε (M (o j)) V := by
    intro u r hr he s hs s' hs' hss
    exact hv u hr he s hs s' hs' (hss.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMj hd.le) (td_nonneg _ _)))
  have hper' : Periodic3 (fun u => W u * P j u) :=
    fun x y he => congrArg₂ (· * ·) (hper x y he) ((hP j).1 x y he)
  have hs' (u) (hu : W u * P j u ≠ 0) :
      L (o j)*d ≤ td u p ∧ L (o j)*ε ≤ td u p ∧ ε ≤ d^(2/3:ℝ) * td u p^(1/3:ℝ) := by
    obtain ⟨hd',he',hr⟩ := hs u (left_ne_zero_of_mul hu)
    exact ⟨(mul_le_mul_of_nonneg_right hLj hd.le).trans hd',
      (mul_le_mul_of_nonneg_right hLj hε.1.le).trans he',hr⟩
  have hloc := hbound j w Y U f t ε b B B' hw ((le_min_iff.mp hη).2.trans hδj)
    ((le_min_iff.mp hsm).2.trans hδj) hlen hstar hε h p q hd hb hv' hsi hwi
    (fun u => W u * P j u) hper' (hcont.mul (hP j).2.1) (hp j).1
    (fun u hu => hsupp j u (right_ne_zero_of_mul hu)) hs' (hp j).2
  have hm := edge_integral_mono hχ hε h hd hMj
  exact hloc.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hm p) (hm q)) le_rfl) (mul_nonneg (hC j).le h.2.2.1)) le_rfl)

end ColdSheet.Three.Geometry
