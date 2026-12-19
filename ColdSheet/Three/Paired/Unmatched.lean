/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Combine
import ColdSheet.Three.Paired.Regular
import ColdSheet.Three.Edge.Small

/-! A summand outside the other chart is paid for by the endpoint integral. -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry.Paired

variable {i : Fin 3} {K : Field} {χ W : Potential} {X Y : Sheet} {U : ℝ → Field}
    {w : Window} {f : ℝ → ℝ} {o p q r : E} {z : Z} {t ε b B B' d T M N L R δ c C D : ℝ}

structure Scales (R δ M N T : ℝ) : Prop where
  rad : 0 < R
  small : R ≤ 1/4
  tol : 0 < δ
  motion : 0 < M
  reg : 0 < N
  large : 2 ≤ T
  h₁ : 4*(M+1) ≤ T
  h₂ : 4*M ≤ R*T
  h₃ : 4*(1+N) ≤ δ*T

structure Support (W : Potential) (o p : E) (R T d ε : ℝ) : Prop where
  loc : ∀ u, W u ≠ 0 → td u o < R/2
  sep : ∀ u, W u ≠ 0 → 2*T*d ≤ td u p ∧ 2*T*ε ≤ td u p ∧
    ε ≤ d^(2/3:ℝ) * td u p^(1/3:ℝ)

lemma Support.sep' (h : Support W o p R T d ε) (hT : 2 ≤ T)
    (hd : 0 < d) (hp : td p q ≤ d) {u : E} (hw : W u ≠ 0) :
    T*d ≤ td u q ∧ T*ε ≤ td u q := by
  obtain ⟨h₁,h₂,_⟩ := h.sep u hw
  have h₃ := td_triangle u q p
  rw [td_comm q p] at h₃
  have h₄ := mul_le_mul_of_nonneg_right hT hd.le
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hp,hd]

lemma Scales.active (hs : Scales R δ M N T) (hw : Support W o p R T d ε)
    (hχ : Mollifier χ) (hd : 0 < d) (he : 0 < ε) (hp : td p q ≤ d)
    (z : Z) (hz : z ∈ cylinder w t o) (ha : spot χ ε Y U f W p q z ≠ 0) :
    z ∈ domain Y w t o R δ q := by
  obtain ⟨hne,hgap⟩ := spot_active hχ he ha
  obtain ⟨ht,ht'⟩ := hw.sep' hs.large hd hp hne
  have hb := (size_bounds hs.rad hs.tol hs.motion hs.reg hs.h₁ hs.h₂ hs.h₃
    hd he (td_le_one _ _) ht ht').2.2
  refine ⟨hz.1,?_,?_⟩
  · rw [← tile_norm hz.2]
    exact (hw.loc _ hne).trans (half_lt_self hs.rad)
  · exact hgap.trans_lt (((lt_add_of_pos_right _ (mul_pos hs.reg hd)).trans hb).trans_le
      (mul_le_mul_of_nonneg_left (half_le_self (td_nonneg _ _)) hs.tol.le))

lemma window_power (hy : MapClass X Y w t) {s : ℝ} (hs : s ∈ w.interval t)
    {u : E} (hu : 0 < td u p) (hr : td u p ≤ 2*td u q) (hq : 0 < td u q) :
    td p u ^ w.α s ≤ 2*td u q ^ w.α t := by
  have ht : t ∈ w.interval t := right_mem_Icc.mpr hy.1.1
  have ha := (hy.2.2.2.2.2.2 t ht).1
  have ha' : w.α t ∈ Icc (0:ℝ) 1 :=
    ⟨hy.2.2.2.1.le.trans ha.1,ha.2.trans (hy.2.2.2.2.1.le.trans (by norm_num))⟩
  rw [td_comm p u]
  exact (Real.rpow_le_rpow_of_exponent_ge hu (td_le_one _ _)
    (hy.2.2.1 hs ht hs.2)).trans (near_rpow (by norm_num) ha' hu.le hr hq)

lemma spot_norm (h : LinearData K χ X Y U w f t ε b B B')
    (hr : Regular Y w t N) (hN : 0 < N) (hL : 0 < L) (hw : ∀ u, |W u| ≤ L)
    (hC : 2*L*N ≤ C) (hs : z.1 ∈ w.interval t) (hp : 0 < td z.2 p)
    (hq : 0 < td z.2 q) (hle : td z.2 p ≤ 2*td z.2 q) (he : z ∈ edgeRegion w t q d M) :
    ‖spot χ ε Y U f W p q z‖ ≤ C*B*edgeTerm χ ε Y w t f q d M z := by
  have hB := h.2.2.1
  have hpow := window_power h.2.2.2.2.1 hs hp hle hq
  have hU := ((h.2.2.2.2.2.2.2.1 z.1 hs).1 p z.2).trans
    (mul_le_mul_of_nonneg_left hpow hB)
  have hA := (contact (A Y z.1 z.2)).le_of_opNorm_le ((hr z.1 hs).1 z.2).2.2
    (U z.1 p - U z.1 z.2)
  rw [edgeTerm,indicator_of_mem he,spot,meanTerm]
  simp only [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hw z.2)
    (mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hU hN.le))
      (abs_nonneg (f z.1))) (by positivity) hL.le) (abs_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB)
    (by positivity))
  exact le_of_eq (by ring)

lemma Scales.unmatched (hs : Scales R δ M N T) (hw : Support W o p R T d ε)
    (hχ : Mollifier χ) (h : LinearData K χ X Y U w f t ε b B B')
    (hr : Regular Y w t N) (hL : 0 < L) (hW : ∀ u, |W u| ≤ L) (hC : 2*L*N ≤ C)
    (hc : 0 < c) (hD : 0 < D) (hh : 2*D*N ≤ M) (hb : Bounds i Y w t o R δ c D)
    (hd : 0 < d) (hp : td p q ≤ d) (ho : ‖q-r‖ = d)
    (z : Z) (hz : z ∈ domain Y w t o R δ q)
    (hx : chart i Y q z ∉ chart i Y r '' domain Y w t o R δ r) :
    ‖spot χ ε Y U f W p q z‖ ≤ C*B*edgeTerm χ ε Y w t f q d M z := by
  by_cases ha : spot χ ε Y U f W p q z = 0
  · rw [ha,norm_zero]
    exact mul_nonneg (mul_nonneg ((mul_pos (mul_pos (by norm_num) hL) hs.reg).le.trans hC)
      h.2.2.1) (edge_nonneg _ _ _ _ _ _ _ _ _ _)
  obtain ⟨hne,hgap⟩ := spot_active hχ h.1 ha
  obtain ⟨ht,ht'⟩ := hw.sep' hs.large hd hp hne
  have hu := hw.loc _ hne
  rw [td_norm_sub _ _ (hz.2.1.le.trans (hs.small.trans (by norm_num)))] at hu
  have he : z ∈ edgeRegion w t q d M := by
    by_contra hne'
    exact hx (matched hs.rad hs.tol hs.motion hs.reg hc hD hh hs.h₁ hs.h₂ hs.h₃
      h.2.2.2.2.1 hb (fun s hmem => (hr s hmem).2.1) hd h.1 ho ht ht' hu hgap hz hne')
  have hT := mul_le_mul_of_nonneg_right hs.large hd.le
  have htq : d ≤ td z.2 q := by linarith only [hT,ht,hd]
  have htp := (hw.sep _ hne).1
  refine spot_norm h hr hs.reg hL hW hC (Ioo_subset_Icc_self hz.1)
    (by linarith only [hT,htp,hd]) (hd.trans_le htq) ?_ he
  have htr := td_triangle z.2 q p
  rw [td_comm q p] at htr
  linarith only [htr,hp,htq]

end ColdSheet.Three.Geometry.Paired
