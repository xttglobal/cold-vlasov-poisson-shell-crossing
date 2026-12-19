/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Data
import ColdSheet.Three.Stability.Error
import ColdSheet.Three.Stability.Mean

/-! # Stability down to the smoothing error (Section 7.4) -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Stability
open Sheet
variable {K : Field} {Γ χ φ : Potential} {R X Y : Sheet} {w : Window}
    {T C L σ ε e B : ℝ}

theorem comparison (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : e ∈ Ioc (0:ℝ) ε)
    (hX : SoftSheet K χ e φ X T) (hY : SoftSheet K χ ε φ Y T)
    (hT : 0 < T) (hL : 0 ≤ L)
    (hvx : Limit.velocityBound X T L) (hvy : Limit.velocityBound Y T L)
    (hmap : ∀ l ∈ Icc (0:ℝ) 1, MapClass R (mix X Y l) w T)
    (hlin : LinearEstimate K χ R w ε C) (hC : 0 ≤ C) (hα : w.aMax ≤ 1/4)
    (hσ : 20*C*σ ≤ 1) (h1 : T-w.start ≤ 1) (hshort : (T-w.start)^(1/4:ℝ) ≤ σ)
    (hslope : ∀ t ∈ w.interval T, ∀ z ∈ w.interval t, cut t w.start z ≤ σ * (w.α z - w.α t))
    (hs0 : 0 ≤ w.start)
    (hinc : ∀ t ∈ w.interval T, ∀ r ∈ w.interval t, ∀ p q,
      ‖pair X Y t p q - pair X Y r p q‖ ≤ 2*(1/4) * td p q * (t-r))
    (hB : B ∈ Ioc (0:ℝ) 1)
    (hinit : ∀ t ∈ Icc 0 w.start, ∀ q, ‖Y.x t q - X.x t q‖ ≤ B)
    (hstart : ∀ p q, ‖pair X Y w.start p q‖ ≤ B/4 * td p q)
    (hv : ∀ p q, ‖(Y.v w.start p - Y.v w.start q) - (X.v w.start p - X.v w.start q)‖ ≤ B^2/32)
    (hgap : ∀ q, (∫ z, ‖Limit.pairKernel (softened K χ ε) X q z -
      Limit.pairKernel (softened K χ e) X q z‖ ∂labelsTime T) ≤ B^2/32) :
    ∀ t ∈ Icc 0 T, ∀ q, ‖Y.x t q - X.x t q‖ ≤ 2 * B := by
  have hx := Limit.regularity_of_smooth hT hX hL hvx
  have hy := Limit.regularity_of_smooth hT hY hL hvy
  have hs := softBounds hg hχ
  have ham (t) (ht : t ∈ w.interval T) : w.α t ∈ Icc (0:ℝ) (1/4) := by
    have hm := hmap 0 ⟨le_rfl,zero_le_one⟩
    have ha := (hm.2.2.2.2.2.2 t ht).1
    exact ⟨hm.2.2.2.1.le.trans ha.1,ha.2.trans hα⟩
  have ha (t) (ht : t ∈ w.interval T) : w.α t ∈ Icc (0:ℝ) 1 :=
    ⟨(ham t ht).1,(ham t ht).2.trans (by norm_num)⟩
  have hc : Control X Y w.α w.start T B := by
    have hsmall : 2*(1/4)*Real.sqrt (T-w.start) ≤ 1/2 := by
      have hs := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at hs
      linarith only [hs]
    refine contract (by norm_num : (0:ℝ) ≤ 1/4) hB ha hsmall h1 hinc ?_
    intro b hb hctrl t ht r hr p q hd hfar
    have hb0 := hB.1.trans_le hb.1
    have h2 : B^2/32 ≤ b^2/32 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hB.1.le hb.1 _) (by norm_num)
    refine cost hs he hx hy hX hY (fun q => (hgap q).trans h2)
      (fun p q => (hv p q).trans h2) hs0 ht.2 hr ((sub_le_sub ht.2 hr.1).trans h1)
      hd (ham t ht).2 hb0.le hfar ?_
    exact variation hs he hX hY hmap hlin hC hα hσ h1 hshort hslope hs0 ⟨hb0,hb.2⟩
      (fun p q => (hstart p q).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hb.1 (by norm_num)) (td_nonneg p q))) ha hctrl ht hr hd hfar
  intro t ht q
  rcases le_total t w.start with h|h
  · exact (hinit t ⟨ht.1,h⟩ q).trans (by linarith [hB.1])
  have htw : t ∈ w.interval T := ⟨h,ht.2⟩
  refine position_of_pair hg hχ (he.1.trans_le he.2) he.1 hx hy hX hY ht ?_ q
  intro p q'
  have hinc := hc t htw w.start ⟨le_rfl,h⟩ p q'
  have hd := td_nonneg p q'
  have hl := td_le_one p q'
  have hp := (gain_le (a := w.α t) (h := t-w.start) hd).trans
    (Real.rpow_le_one hd hl (ha t htw).1)
  refine (norm_le_norm_sub_add _ (pair X Y w.start p q')).trans ?_
  have h₁ := hinc.trans (mul_le_of_le_one_right hB.1.le hp)
  have h₂ := (hstart p q').trans (mul_le_of_le_one_right (div_nonneg hB.1.le (by norm_num)) hl)
  linarith only [h₁,h₂,hB.1]

end ColdSheet.Three.Stability
