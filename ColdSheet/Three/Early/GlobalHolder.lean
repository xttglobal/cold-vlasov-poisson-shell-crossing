/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.Holder

/-! # Join the Hölder bounds before and across the crossing -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Early

variable {Γ χ φ : Potential} {K : Field} {X : Sheet} {w : Window} {T β : ℝ}

lemma holder_weaken {f : E → Mat} {b B α : ℝ} (hf : HolderBound f α b)
    (hB : 0 ≤ B) (hb : b ≤ B) (hβ : 0 ≤ β) (ha : β ≤ α) : HolderBound f β B := by
  intro p q
  exact (hf p q).trans (mul_le_mul hb
    (Real.rpow_le_rpow_of_exponent_ge' (td_nonneg p q) (td_le_one p q) hβ ha)
    (Real.rpow_nonneg (td_nonneg p q) _) hB)

lemma holder_sum {f g : E → Mat} {B C : ℝ} (he : HolderBound (f-g) β B)
    (hg : HolderBound g β C) : HolderBound f β (B+C) := by
  intro p q
  have hh := he p q
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm] at hh
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (g p-g q)).trans (add_le_add hh (hg p q))

theorem global_holder_of_le (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 w.τ)) (hi : Inputs X w.τ) (h0 : 0 ≤ w.start)
    (hs : w.start < w.τ) (hT : w.start < T) (hβ : β ∈ Ioc (0:ℝ) (1/32)) (ha : β ≤ w.aMin) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass X Y w T →
      ∀ t ∈ Icc 0 T, HolderBound (A Y t) β B := by
  obtain ⟨C,hC,hc'⟩ := holder_estimate hg hχ hc hi h0 hs hT
  obtain ⟨D,hD,hd⟩ := (hi.2.2.2.2 β ⟨hβ.1,hβ.2.trans_lt (by norm_num)⟩).2.2
  let B := max (C+D) w.BStar
  have hB : 0 < B := (add_pos hC hD).trans_le (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [hc',Ioc_mem_nhdsGT zero_lt_one] with ε hh he Y hy hm t ht
  rcases le_total t w.start with h | h
  · have he' := (hh Y hy t ⟨ht.1,h⟩).1
    have hle : C*ε^(1/4:ℝ) ≤ C :=
      mul_le_of_le_one_right hC.le (Real.rpow_le_one he.1.le he.2 (by norm_num))
    have ht' := (hd t ⟨ht.1,h.trans hs.le⟩).1
    exact holder_weaken (holder_sum (holder_weaken he' hC.le hle hβ.1.le hβ.2) ht')
      hB.le (le_max_left _ _) hβ.1.le le_rfl
  obtain ⟨hα,_,_,hb,_⟩ := hm.2.2.2.2.2.2 t ⟨h,ht.2⟩
  exact holder_weaken hb hB.le (le_max_right _ _) hβ.1.le (ha.trans hα.1)

theorem global_holder (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hc : Classical K φ X (Ico 0 w.τ)) (hi : Inputs X w.τ) (h0 : 0 ≤ w.start)
    (hs : w.start < w.τ) (hT : w.start < T) (ha : 1/64 ≤ w.aMin) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass X Y w T →
      ∀ t ∈ Icc 0 T, HolderBound (A Y t) (1/64) B :=
  global_holder_of_le hg hχ hc hi h0 hs hT ⟨by norm_num,by norm_num⟩ ha

end ColdSheet.Three.Early
