/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Unmatched
import ColdSheet.Three.Edge.Amplitude

/-! On the overlap the gap, and hence the bump itself, is unchanged. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry.Paired

variable {i : Fin 3} {K : Field} {χ W : Potential} {X Y : Sheet} {U : ℝ → Field}
    {w : Window} {f : ℝ → ℝ} {o p q u v : E} {z y : Z}
    {t ε b B B' d T M N L R δ c C D H V : ℝ}

lemma chart_bump (he : chart i Y p z = chart i Y q y) :
    bumpValue χ ε Y p z = bumpValue χ ε Y q y := by
  have he' : gap Y z.1 z.2 p = gap Y y.1 y.2 q := congrArg Prod.snd he
  simpa only [bumpValue,gap,neg_sub] using congrArg (fun x => bump χ ε (-x)) he'

lemma Scales.overlap_radius (hs : Scales R δ M N T) (hw : Support W o p R T d ε)
    (hd : 0 < d) (hp : td p q ≤ d) (hu : ‖u-v‖ ≤ M*d) (ha : W u ≠ 0 ∨ W v ≠ 0) :
    d ≤ td u p ∧ td u p/2 ≤ td v q ∧ td v q ≤ 2*td u p := by
  have hm := mul_pos hs.motion hd
  have ht := mul_le_mul_of_nonneg_right hs.h₁ hd.le
  have hv := (td_le_norm_sub _ _).trans hu
  have htr := td_triangle v u p
  rw [td_comm v u] at htr
  have hl : M*d+d ≤ td u p/2 := by
    rcases ha with ha | ha
    · linarith only [hm,ht,(hw.sep u ha).1,hd]
    · linarith only [hm,ht,hv,htr,(hw.sep v ha).1,hd]
  refine ⟨by linarith only [hl,hm,hd],radius_transfer hp hu hl,?_⟩
  have htr' := td_triangle v u q
  rw [td_comm v u] at htr'
  linarith only [hl,htr',hv,hp,td_triangle u p q,hd,hm]

lemma weighted_comparison {C₀ : ℝ} (hC : C₀ ≤ C) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hd : d ∈ Ioc (0:ℝ) 1) (hr : d ≤ td z.2 p)
    (he : chart i Y p z = chart i Y q y)
    (ha : ‖W z.2 • meanTerm Y U f p z - (det (derivative i Y p z) / det (derivative i Y q y)) •
      (W y.2 • meanTerm Y U f p y)‖ ≤
        C₀*B*(min (weightSup w t f) (d/td z.2 p) * td z.2 p ^ w.α t) +
        C₀*(B+B')*speedCost w t f d (td z.2 p)) :
    ‖spot χ ε Y U f W p p z - (det (derivative i Y p z) / det (derivative i Y q y)) •
      spot χ ε Y U f W p q y‖ ≤ C*B*speedWeightTerm χ ε Y w t f p d z +
        C*(B+B')*speedTerm χ ε Y w t f p d z := by
  have hn := speed_nonneg (χ:=χ) (ε:=ε) (Y:=Y) (w:=w) (t:=t) (f:=f) hd p z
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB) hn.2)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (add_nonneg hB hB')) hn.1))
  have hz : z ∈ {x : Z | d ≤ td x.2 p} := hr
  rw [spot,spot,← chart_bump he,smul_comm (_ / _) (bumpValue χ ε Y p z),← smul_sub,
    norm_smul,Real.norm_eq_abs,speedWeightTerm,speedTerm,indicator_of_mem hz,indicator_of_mem hz]
  exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (le_of_eq (by ring))

lemma Scales.comparison (hs : Scales R δ M N T) (i : Fin 3) (hc : 0 < c)
    (hD : 0 < D) (hh : 2*D*N ≤ M) (hL : 0 < L) (hH : 0 < H) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧ 2*L*N ≤ C ∧
    ∀ {K : Field} {χ W : Potential} {X Y : Sheet} {U : ℝ → Field}
      {w : Window} {f : ℝ → ℝ} {o p q : E} {t ε b B B' d : ℝ},
    Mollifier χ → LinearData K χ X Y U w f t ε b B B' → w.BStar ≤ H →
    Regular Y w t N → Bounds i Y w t o R δ c D → d ∈ Ioc (0:ℝ) 1 →
    ‖p-q‖ = d → SpeedBound Y w t p d ε M V → Support W o p R T d ε →
    (∀ u, |W u| ≤ L) → (∀ u v, 0 < td u p → |W u-W v| ≤ L*td u v/td u p) →
    ∀ z ∈ domain Y w t o R δ p, ∀ y ∈ domain Y w t o R δ q, chart i Y p z = chart i Y q y →
    ‖spot χ ε Y U f W p p z - (det (derivative i Y p z) / det (derivative i Y q y)) •
      spot χ ε Y U f W p q y‖ ≤ C*B*speedWeightTerm χ ε Y w t f p d z +
        C*(B+B')*speedTerm χ ε Y w t f p d z := by
  obtain ⟨C₀,hC₀,ha⟩ := amplitude_comparison i hc hs.reg hL hs.motion hH hV
  let C := max C₀ (2*L*N)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C,hC,le_max_right _ _,?_⟩
  intro K χ W X Y U w f o p q t ε b B B' d hχ h hH' hr hb hd ho hv hw hW hl z hz y hy he
  have hn := speed_nonneg (χ:=χ) (ε:=ε) (Y:=Y) (w:=w) (t:=t) (f:=f) hd p z
  have hcst := add_nonneg (mul_nonneg (mul_nonneg hC.le h.2.2.1) hn.2)
    (mul_nonneg (mul_nonneg hC.le (add_nonneg h.2.2.1 h.2.2.2.1)) hn.1)
  by_cases hzero : bumpValue χ ε Y p z = 0
  · simpa only [spot,← chart_bump he,hzero,zero_smul,smul_zero,sub_zero,norm_zero] using hcst
  by_cases ha' : W z.2 ≠ 0 ∨ W y.2 ≠ 0
  case neg =>
    push Not at ha'
    simpa only [spot,ha'.1,ha'.2,zero_smul,smul_zero,sub_zero,norm_zero] using hcst
  have hp := (td_le_norm_sub _ _).trans ho.le
  have hnear : ‖chart i Y p z-chart i Y q y‖ ≤ N*d := by
    rw [he,sub_self,norm_zero]
    exact mul_nonneg hs.reg.le hd.1.le
  have hclose := close_charts hb hD hh (fun s hmem => (hr s hmem).2.1)
    ho hz (domain_sub _ _ _ _ _ _ _ hy) hnear
  obtain ⟨hu,ht⟩ := bounds_parts hclose
  obtain ⟨hdr,hr₁,hr₂⟩ := hs.overlap_radius hw hd.1 hp hu ha'
  have hpos := hd.1.trans_le hdr
  have htime := (le_div_iff₀ hpos).mpr ht
  have h₁ := (domain_sub _ _ _ _ _ _ _ hz).1
  have h₂ := (domain_sub _ _ _ _ _ _ _ hy).1
  refine weighted_comparison (le_max_left _ _) h.2.2.1 h.2.2.2.1 hd hdr he
    (ha h hr hH' h₁ h₂ hd.1 hdr hp ((td_le_norm_sub _ _).trans hu) htime hr₁ hr₂
      (hb q y hy).1 (hW _) (hW _) (hl _ _ hpos) ?_)
  intro hne
  obtain ⟨_,_,hbound⟩ := bump_bound hχ
  exact hv _ hdr (hw.sep _ hne).2.2 _ h₁ _ h₂ htime
    (by rw [td_comm]; exact (hbound ε h.1 _ _).2 hzero)

end ColdSheet.Three.Geometry.Paired
