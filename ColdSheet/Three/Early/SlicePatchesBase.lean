/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SliceForce
import ColdSheet.Three.Early.GlobalHolder

/-! # A uniform force bound from finitely many transverse coordinate charts -/

noncomputable section
open Set
namespace ColdSheet.Three.Early
open Geometry

variable {Γ χ φ : Potential} {K : Field} {R : Sheet} {τ : ℝ}

private lemma common_lower {n : ℕ} (f : Fin n → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ j, d ≤ f j := by
  obtain ⟨d,hd,hle⟩ := isCompact_univ.exists_forall_le'
    (continuous_of_discreteTopology (f := f)).continuousOn (fun j _ => hf j)
  exact ⟨min d 1,⟨lt_min hd zero_lt_one,min_le_right _ _⟩,
    fun j => (min_le_left _ _).trans (hle j (mem_univ j))⟩

lemma finite_charts_force (hg : IsGreen Γ K) (hχ : Mollifier χ)
    {β H : ℝ} (hβ : β ∈ Ioc (0:ℝ) 1) (hH : 0 < H)
    {n : ℕ} {L : ℝ} {W : Fin n → Potential} (hL : 0 < L)
    (hp : ∀ u, ∑ j, W j u = 1)
    (hw : ∀ j, Periodic3 (W j) ∧ Continuous (W j) ∧ HolderBound (W j) β L ∧ ∀ u, ‖W j u‖ ≤ L)
    (hchart : ∀ j, ∃ (i : Fin 3) (k δ : ℝ), 0 < k ∧ 0 < δ ∧
      ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.C₀*w.h ≤ δ → MapClass R Y w t →
      ∀ s ∈ w.interval t, ∀ (x p : E), ∃ c : E, let P := eraseCoord i
        let y := p + P c
        ∀ z, W j (y+P z) ≠ 0 ∨ W j (y-P z) ≠ 0 →
          k*(td x (Y.x s y) + td (P z) 0) ≤ td x (Y.x s (y+P z)) ∧
          k*(td x (Y.x s y) + td (P z) 0) ≤ td x (Y.x s (y-P z))) :
    ∃ δ G : ℝ, 0 < δ ∧ 0 < G ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ),
      w.τ = τ → w.C₀*w.h ≤ δ → β ≤ w.aMin → w.BStar ≤ H → MapClass R Y w t →
      ∀ s ∈ w.interval t, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ q,
        ‖F (softened K χ ε) (Y.x s) q‖ ≤ G/2 := by
  choose i k δ hk hδ hc using hchart
  obtain ⟨d,hd,hsm⟩ := common_lower δ hδ
  obtain ⟨a,ha,hak⟩ := common_lower k hk
  obtain ⟨G,hG,hg'⟩ := force_of_charts hg hχ ha hL hH hβ.1 n
  refine ⟨d,2*G,hd.1,by positivity,?_⟩
  intro w Y t hτ hd' hb hB hy s hs ε he
  rw [mul_div_cancel_left₀ G (by norm_num : (2:ℝ) ≠ 0)]
  obtain ⟨ha',_,_,hA,_⟩ := hy.2.2.2.2.2.2 s hs
  have hA' := holder_weaken hA hH.le hB hβ.1.le (hb.trans ha'.1)
  apply hg' ε he _ (hy.2.1.1 s hs).1 (hy.2.1.2.1 s hs) hA' W i hp hw
  intro j x p
  obtain ⟨c,hc'⟩ := hc j w Y t hτ (hd'.trans (hsm j)) hy s hs x p
  refine ⟨c,?_⟩
  intro P y z hz
  have hl := mul_le_mul_of_nonneg_right (hak j)
    (add_nonneg (td_nonneg x (Y.x s y)) (td_nonneg (P z) 0))
  exact ⟨hl.trans (hc' z hz).1,hl.trans (hc' z hz).2⟩

end ColdSheet.Three.Early
