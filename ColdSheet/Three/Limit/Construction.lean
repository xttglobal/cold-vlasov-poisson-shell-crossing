/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.CountForce
import ColdSheet.Three.Limit.Class
import ColdSheet.Three.Sheet.Classical
import ColdSheet.Three.Soft.Exists
import ColdSheet.Three.Limit.Persistence
import ColdSheet.Three.Transport
import ColdSheet.Three.Sheet.ParticleRate

/-! # From the uniform softened estimates to A(i) and A(iv)

The comparison of two softenings is only in position. We use the same
space-time count for the L¹ convergence of the field, the lattice estimate,
and the limiting sheet. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ColdSheet.Three.Limit
variable {Γ χ φ : Potential} {K : Field} {X R : Sheet} {θ C T : ℝ}

theorem soft_mono {C' : ℝ} (h : SoftRate K χ φ X T θ C) (hle : C ≤ C') :
    SoftRate K χ φ X T θ C' := by
  filter_upwards [h,self_mem_nhdsWithin] with ε he hp
  refine ⟨he.1,fun Y hY t ht q => ?_⟩
  have hb := he.2 Y hY t ht q
  have he0 : 0 ≤ ε := le_of_lt hp
  exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg he0 _)),
    hb.2.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg he0 _))⟩

theorem lattice_mono {C' c₀ c : ℝ} (h : LatticeRate K χ φ X T c₀ c C) (hle : C ≤ C') :
    LatticeRate K χ φ X T c₀ c C' := by
  intro n hn
  refine ⟨(h n hn).1,fun P hP t ht => ((h n hn).2 P hP t ht).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)

theorem construction (hg : IsGreen Γ K) (hχ : Mollifier χ) (hφ : SmoothMeanZero φ)
    (hτ : 0 < tStar K φ) (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (w : Window) (T η θ C L β B δ D : ℝ),
      w.τ = tStar K φ → 0 ≤ w.start → w.start ≤ tStar K φ → tStar K φ < T →
      w.C₀ * w.h ≤ κ → 0 ≤ w.η → w.η ≤ κ → 2*w.η ≤ η → 0 < η →
      0 < θ → 0 < C → 0 ≤ L → 0 < β → 0 ≤ B → δ ∈ Ioc (0:ℝ) 1 → 0 < D →
      -- The uniform bounds on the softened sheets (Sections 5 and 7).
      (∀ ε ∈ Ioc (0:ℝ) δ, ∀ Y, SoftSheet K χ ε φ Y T →
        velocityBound Y T L ∧ (∀ t ∈ Icc 0 T, HolderBound (A Y t) β B) ∧
        MapClass R Y w T ∧ BallCount Y (Icc 0 T) D) →
      PositionEstimate K χ φ T θ C δ →
      ∃ (X : Sheet) (c₀ c M : ℝ), 0 < c₀ ∧ 0 < c ∧ 0 < M ∧
        Extension K φ X T ∧ MapClass R X w T ∧ Oscillation X (tStar K φ) T η ∧ BallCount X (Icc 0 T) (8*D) ∧
        SoftRate K χ φ X T θ M ∧ LatticeRate K χ φ X T c₀ c M := by
  obtain ⟨κ,hκ,hmarg⟩ := regular_marginals hτ hc hi
  refine ⟨κ,hκ,?_⟩
  intro w T η θ C L β B δ D hw hs0 hs hT hsmall hηw hη hη' hη0 hθ hC hL hβ hB hδ hD hbound hpos
  have hT0 := hτ.trans hT
  have hsoft := softBounds hg hχ
  have hex (ε) (hε : ε ∈ Ioc (0:ℝ) δ) :=
    soft_exists hg hχ hφ hT0.le (ε := ε) ⟨hε.1,hε.2.trans hδ.2⟩
  obtain ⟨X,e,Z,hinit,hr,hh,he,he0,hz,hlim,hsoftRate⟩ := soft_limit hT0 hC.le hL hB hβ hθ
    hδ.1 hex (fun ε hε Y hy => (hbound ε hε Y hy).1)
    (fun ε hε Y hy => (hbound ε hε Y hy).2.1) hpos
  have hm (n) := hbound _ (he n) _ (hz n)
  have hmap (n) := (hm n).2.2.1
  have hcount (n) := (hm n).2.2.2
  have hclass := class_limit (w := w) (hw.symm ▸ hτ) (K := K) (φ := φ)
    (hw.symm ▸ hc) (hw.symm ▸ hi) hs0 hηw hr hlim hmap
  have hcnt := count_limit hD.le hlim hcount
  have hosc := oscillation_limit hτ hc hi hw hs hη0.le hη' hr hlim hmap
  have hui := pair_uniform hsoft hD.le hT0.le
    (fun n => regularity_of_smooth hT0 (hz n) hL (hm n).1)
    (e := e) (fun n => ⟨(he n).1,(he n).2.trans hδ.2⟩) hcount
  have heq := sheetEq_of_uniformIntegrable hg hχ hT0.le hlim
    (fun n => (he n).1) he0 hz (off_diagonal_count hcnt) hui
  have hreg : RegularSheet K φ X T := ⟨hinit,hr,⟨β,B,hβ,hB,hh⟩,heq⟩
  have hcl := Sheet.classical_of_regular hg hτ hc hreg hT.le
  have ha := hmarg hw hs hsmall hη hcl hr hlim hmap
  have hext : Extension K φ X T :=
    ⟨hcl,hreg,weak_of_regular hg.2.1 hg.measurable hT0.le hr heq,ha⟩
  have hM : 0 < max C (2*C+2*L) := hC.trans_le (le_max_left _ _)
  obtain ⟨c₀,c,M,hc₀,hc',hM',hpart⟩ :=
    Sheet.lattice_of_log2 hsoft hT0.le hreg hθ hM hsoftRate (by
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨8*D*(2+(Real.log 2)⁻¹)^2,by positivity,?_⟩
      filter_upwards [Ioc_mem_nhdsGT hδ.1] with ε hε Y hY
      have hy := hbound _ hε _ hY
      exact log_square hD.le hT0.le (regularity_of_smooth hT0 hY hL hy.1)
        ⟨hε.1,hε.2.trans hδ.2⟩ hy.2.2.2)
  exact ⟨X,c₀,c,max (max C (2*C+2*L)) M,hc₀,hc',hM'.trans_le (le_max_right _ _),hext,
    hclass,hosc,hcnt,soft_mono hsoftRate (le_max_left _ _),
    lattice_mono hpart (le_max_right _ _)⟩

end ColdSheet.Three.Limit
