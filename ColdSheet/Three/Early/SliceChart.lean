/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SliceTaylor
import ColdSheet.Three.Limit.CountForce

/-! # Estimate on a single chart with a transverse two-dimensional plane -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Early
open Geometry Limit

variable {Γ χ W : Potential} {K Y : Field} {β Q L k ε : ℝ}

private lemma weight_pair (_hL : 0 ≤ L) (hW : HolderBound W β L) (y v : E) :
    ‖W (y+v) - W (y-v)‖ ≤ (2*L) * td v 0 ^ β := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (W y) _).trans ?_
  have hp := hW (y+v) y
  have hm := hW y (y-v)
  rw [← td_sub,add_sub_cancel_left] at hp
  rw [← td_sub,sub_sub_cancel] at hm
  rw [two_mul,add_mul]
  exact add_le_add hp hm

private lemma add_soft (hk : k ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    {s r d : ℝ} (hs : 0 ≤ s) (h : k*(s+d) ≤ r) :
    k*(max ε s+d) ≤ ε+r := by
  rcases le_total s ε with h'|h'
  · rw [max_eq_left h']
    linarith only [h,mul_nonneg hk.1.le hs,mul_le_of_le_one_left he.le hk.2]
  rw [max_eq_right h']
  exact h.trans (le_add_of_nonneg_left he.le)

theorem slice_chart (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hk : k ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hQ : 0 < Q) (hβ : 0 < β) :
    ∃ G : ℝ, 0 < G ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      ∀ (Y : Field) (W : Potential) (P : Mat), Lift Y → Differentiable ℝ Y →
      HolderBound (fderiv ℝ Y) β Q → Periodic3 W → Continuous W →
      HolderBound W β L → (∀ q, ‖W q‖ ≤ L) →
      (∀ x y, proj x = proj y → proj (P x) = proj (P y)) →
      (∀ j, dq.real {z | td (P z) 0 ≤ scale j} ≤ 4 * scale j ^ 2) →
      ∀ x y, (∀ z, W (y + P z) ≠ 0 ∨ W (y - P z) ≠ 0 →
        k*(td x (Y y) + td (P z) 0) ≤ td x (Y (y + P z)) ∧
        k*(td x (Y y) + td (P z) 0) ≤ td x (Y (y - P z))) →
      ‖∫ z, W (y + P z) • softened K χ ε (x - Y (y + P z)) ∂dq‖ ≤ G := by
  let M := 2+2*Q+2*L
  obtain ⟨G,hG,h⟩ := slice_reflection hg hχ hk.1 (show 0 < M by unfold M; positivity)
    (show (0:ℝ) < 4 by norm_num) hβ
  refine ⟨G,hG,fun ε he Y W P hl hy hA hp hw hW hb hP hcount x y hlow => ?_⟩
  let d := fun z => td (P z) 0
  let a := fun z => W (y + P z)
  let Z := fun z => x - Y (y + P z)
  let δ := max ε (td x (Y y))
  have hd : Measurable d :=
    (continuous_td.comp (P.continuous.prodMk continuous_const)).measurable
  have hδ : δ ∈ Ioc (0:ℝ) 1 :=
    ⟨he.1.trans_le (le_max_left _ _),max_le he.2 (td_le_one _ _)⟩
  have hL' : 2*L ≤ M := le_add_of_nonneg_left (by positivity)
  refine h ε he δ hδ d a Z hd (fun z => ⟨td_nonneg _ _,td_le_one _ _⟩)
    hcount (fun z => (hb _).trans (by linarith only [hL',hL])) ?_ ?_ ?_ ?_
  · intro z
    unfold a
    rw [map_neg,← sub_eq_add_neg]
    exact (weight_pair hL.le hW y (P z)).trans
      (mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg (td_nonneg _ _) _))
  · intro z hz
    unfold a at hz
    unfold Z d
    rw [map_neg,← sub_eq_add_neg] at hz ⊢
    obtain ⟨h₁,h₂⟩ := hlow z hz
    rw [td_sub,td_sub]
    refine ⟨add_soft hk he.1 (td_nonneg _ _) h₁,add_soft hk he.1 (td_nonneg _ _) h₂,?_⟩
    refine (reflected_taylor hl hy hQ.le hβ.le hA x y (P z)).trans ?_
    rw [mul_add]
    have hh := td_nonneg (P z) 0
    have hx : td x (Y y) ≤ δ := le_max_right _ _
    have hQ' : 2*Q ≤ M := by unfold M; linarith
    have h2 : 2 ≤ M := by unfold M; linarith
    exact add_le_add (mul_le_mul h2 hx (td_nonneg _ _) (by positivity))
      (mul_le_mul_of_nonneg_right hQ' (by positivity))
  · have hy' := hy.continuous
    have hk' := ((softBounds hg hχ).1 ε he.1).continuous
    have hz : Continuous (fun z => y + P z) := continuous_const.add P.continuous
    have hZ : Continuous Z := continuous_const.sub (hy'.comp hz)
    exact (hw.comp hz).smul (hk'.comp hZ)
  · intro z r hr
    have heq : proj (y+P z) = proj (y+P r) := by rw [proj_add,proj_add,hP z r hr]
    exact congrArg₂ (· • ·) (hp _ _ heq) (softened_periodic hg.2.1 χ ε _ _
      (show proj (x-Y (y+P z)) = proj (x-Y (y+P r)) by rw [proj_sub,proj_sub,hl.proj_eq heq]))

end ColdSheet.Three.Early
