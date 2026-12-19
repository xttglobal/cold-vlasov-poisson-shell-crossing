/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.LocalResult
import ColdSheet.Three.Paired.Matched

/-! # Local paired estimate

Lift the two observers to a nearest pair in the covering space. On a small
neighborhood of a fixed source label, use the same coordinate for both charts.
The two image differences contribute only at the time endpoints. On their
intersection the bump cancels from the comparison of the amplitudes.
-/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry
open Paired

theorem paired_local {K : Field} {χ φ : Potential} {X : Sheet} {τ : ℝ}
    (hχ : Mollifier χ) (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ))
    (hi : Inputs X τ) : LocalPaired K χ X τ := by
  intro o
  obtain ⟨i,R,δ,c,D,hR,hR',hδ,hc',hD,hbounds⟩ := make_bounds hτ hc hi o
  obtain ⟨δ',N,hδ',hN,hregular⟩ := uniform_regular hτ hc hi
  let M := 2*D*N
  have hM : 0 < M := mul_pos (mul_pos (by norm_num) hD) hN
  obtain ⟨T,hT,h₁,h₂,h₃⟩ := size_choice hR hδ hM hN
  have hs : Scales R δ M N T := ⟨hR,hR',hδ,hM,hN,hT,h₁,h₂,h₃⟩
  refine ⟨R/2,min δ δ',2*T,M,half_pos hR,lt_min hδ hδ',by linarith only [hT],hM,?_⟩
  intro H L V hH hL hV
  obtain ⟨C,hC,hC',hcomp⟩ := hs.comparison i hc' hD le_rfl hL hH hV
  refine ⟨C,hC,?_⟩
  intro w Y U f t ε b B B' hw hη hsm _ hH' he h p q d hd _ hv hsi hwi W hper hcont hW hloc hsep hlip
  have hy := h.2.2.2.2.1
  have hb := hbounds w Y t hw (le_min_iff.mp hη).1 (le_min_iff.mp hsm).1 hy
  have hr := hregular w Y t hw (le_min_iff.mp hη).2 (le_min_iff.mp hsm).2 hy
  have hsup : Support W o p R T d ε := ⟨hloc,hsep⟩
  have hfar (u : E) (hu : W u ≠ 0) : 2*td p q < td u p := by
    change 2*d < td u p
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith only [hT] : 2 < 2*T) hd)
      (hsep u hu).1
  obtain ⟨q',hq',hnear⟩ := nearest q p
  have hnear' : ‖p-q'‖ = d := by rw [norm_sub_rev,hnear,td_comm]
  have hq : td p q' ≤ d := (td_le_norm_sub _ _).trans hnear'.le
  have hp : td p p ≤ d := ((td_zero_iff _ _).mpr rfl).le.trans hd.le
  have hreg (s : ℝ) (hmem : s ∈ w.interval t) (u : E) := ((hr s hmem).1 u).1
  have hint := spot_integrable hχ he h hreg hcont hW p
  have hsplit : (∫ z, W z.2 • shiftTerm χ ε Y U f p q z ∂winMeasure w t) =
      (∫ z, spot χ ε Y U f W p p z ∂winMeasure w t) -
      ∫ z, spot χ ε Y U f W p q' z ∂winMeasure w t := by
    rw [← integral_sub (hint p) (hint q')]
    exact integral_congr_ae ((win_ae w t).mono fun z hz => shift_split hy hq' hfar hz)
  have hedge : (∫ z, edgeTerm χ ε Y w t f q' d M z ∂winMeasure w t) =
      ∫ z, edgeTerm χ ε Y w t f q d M z ∂winMeasure w t :=
    integral_congr_ae ((win_ae w t).mono fun z hz => edge_eq hy hz hq' rfl)
  rw [hsplit,← hedge]
  have hcost (r : E) : Charge w t (edgeTerm χ ε Y w t f r d M) :=
    ⟨edge_periodic hy r,edge_integrable hχ he h r d M,edge_nonneg _ _ _ _ _ _ _ _ _⟩
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd,td_le_one p q⟩
  have hsp := speed_periodic (χ:=χ) (ε:=ε) (f:=f) (d:=d) hy p
  have hnn := speed_nonneg (χ:=χ) (ε:=ε) (Y:=Y) (w:=w) (t:=t) (f:=f) hd' p
  have hweight : Charge w t (speedWeightTerm χ ε Y w t f p d) :=
    ⟨hsp.2,hwi,fun z => (hnn z).2⟩
  have hspeed : Charge w t (speedTerm χ ε Y w t f p d) :=
    ⟨hsp.1,hsi,fun z => (hnn z).1⟩
  exact chart_integral hy hb hδ hc' hR' (mul_nonneg hC.le h.2.2.1)
    (mul_nonneg hC.le (add_nonneg h.2.2.1 h.2.2.2.1))
    (spot_periodic h hper p p) (hint p) (hs.active hsup hχ hd he.1 hp)
    (spot_periodic h hper p q') (hint q') (hs.active hsup hχ hd he.1 hq)
    (hcost p) (hcost q') hweight hspeed
    (hs.unmatched hsup hχ h hr hL hW hC' hc' hD le_rfl hb hd hp hnear')
    (hs.unmatched hsup hχ h hr hL hW hC' hc' hD le_rfl hb hd hq
      ((norm_sub_rev q' p).trans hnear'))
    (hcomp hχ h hH' hr hb hd' hnear' hv hsup hW hlip)

end ColdSheet.Three.Geometry
