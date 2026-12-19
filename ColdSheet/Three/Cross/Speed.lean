/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Velocity
import ColdSheet.Three.Cross.Scale
import ColdSheet.Three.Geometry.BallCount
import ColdSheet.Three.Geometry.Velocity
import ColdSheet.Three.Geometry.Local

/-! # Velocity of the moving contact for the segment between two sheets -/
noncomputable section
open Set MeasureTheory
namespace ColdSheet.Three.Geometry
variable {w : Window} {t D ε a b d C M τ L s s' : ℝ} {X Y Z : Sheet} {p u : E}
  {K : Field} {Γ χ φ : Potential}

lemma velocity_lip_uniform (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ), w.τ = τ → w.η ≤ 1 →
      MapClass X Y w t → ∀ s ∈ w.interval t, ∀ p q, ‖Y.v s p - Y.v s q‖ ≤ L * td p q := by
  obtain ⟨A,hA,_,hv⟩ := endpoint_lipschitz hτ hc hi
  refine ⟨1+A,by positivity,?_⟩
  intro w Y t hw hη hy s hs
  apply periodic_lip (hy.2.1.1 s hs).2.1
  intro p q
  have hh := class_velocity hτ hc hi hw hy hs p q
  simp only [Pi.sub_apply] at hh
  rw [sub_sub_sub_comm] at hh
  have hl := hh.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (X.v τ p-X.v τ q)).trans (add_le_add hl (hv p q))

lemma in_range (hs : s ∈ w.interval t) (hs' : s' ∈ w.interval t) :
    Icc (min s s') (max s s') ⊆ w.interval t :=
  Icc_subset_Icc (le_min hs.1 hs'.1) (max_le hs.2 hs'.2)

lemma constituent_near (hy : MapClass X Y w t) (ha : w.aMax ≤ 1/4)
    (hL : 0 < L) (hM : 0 < M)
    (hv : ∀ z ∈ w.interval t, ‖Y.v z p - Y.v z u‖ ≤ L * td u p)
    (hZ : ∀ z ∈ w.interval t, HolderBound (Z.x z - Y.x z) (w.α z) b)
    (hd : 0 < d) (hb : b ≤ d^(1-w.α t)) (hdr : d ≤ td u p)
    (hs : s ∈ w.interval t) (hs' : s' ∈ w.interval t)
    (hst : |s-s'| ≤ M*d/td u p)
    (he : td (Y.x s p) (Y.x s u) ≤ midGap d (td u p)) :
    ∀ z ∈ Icc (min s s') (max s s'), td (Z.x z p) (Z.x z u) ≤ (2+L*M)*midGap d (td u p) := by
  intro z hz
  have hr := hd.trans_le hdr
  have hz' := in_range hs hs' hz
  have hgap := gap_time hy hs hz' (p := p) (q := u) (W := 0) (δ := L) hr
    (fun y h => by simpa only [smul_zero,sub_zero] using hv y h)
  rw [smul_zero,sub_zero,abs_mul,abs_of_pos hr] at hgap
  have hz0 : |s-z| ≤ |s-s'| := by
    rcases le_total s s' with h|h
    · rw [min_eq_left h,max_eq_right h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.1),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hz.2]
    · rw [min_eq_right h,max_eq_left h] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hz.1]
  have hmid := midGap_range hd hdr
  have hnear := (td_gap_change hgap).trans (add_le_add he
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp (hz0.trans hst) |>.trans
      (mul_le_mul_of_nonneg_left hmid.1 hM.le)) hL.le))
  have hsep := hZ z hz' u p
  simp only [Pi.sub_apply] at hsep
  have hfinal : ‖gap Y z p u - gap Z z p u‖ ≤ midGap d (td u p) := by
    rw [show gap Y z p u-gap Z z p u = Z.x z u-Y.x z u-(Z.x z p-Y.x z p) by unfold gap; abel]
    refine hsep.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
    exact midGap_holder hd hdr (td_le_one _ _) (hy.2.2.1 hz' ⟨hy.1.1,le_rfl⟩ hz'.2)
      ((hy.2.2.2.2.2.2 t ⟨hy.1.1,le_rfl⟩).1.2.trans ha)
  refine (td_gap_change hfinal).trans ((add_le_add hnear le_rfl).trans_eq ?_)
  ring

lemma segment_bound (ha : a ∈ Icc (0:ℝ) 1) {x y : E} (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) :
    ‖(1-a) • x + a • y‖ ≤ D := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha.1,
    abs_of_nonneg (sub_nonneg.mpr ha.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left hy ha.1)).trans_eq (by ring)

theorem speed_bound (hg : IsGreen Γ K) (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℝ, 0 < M → ∃ V : ℝ, 0 < V ∧
    ∀ (w : Window) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ) (t ε b B B' : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → w.h ≤ 1 → w.aMax ≤ 1/4 → ε ≤ 1 →
      LinearData K χ X Y U w f t ε b B B' → ∀ p : E, ∀ d : ℝ, 0 < d →
      b ≤ d ^ (1-w.α t) → ∀ e : ℝ, SpeedBound Y w t p d e M V := by
  obtain ⟨δ,D,hδ,hD,hcnt⟩ := ball_count hτ hc hi
  obtain ⟨L,hL,hlip⟩ := velocity_lip_uniform hτ hc hi
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro M hM
  obtain ⟨A,hA,hacc⟩ := constituent_approach hg hχ hD (by positivity : 0 ≤ 2+L*M)
  refine ⟨2*L+A,by positivity,?_⟩
  intro w Y U f t ε b B B' hw hη hsm hlen ha he h p d hd hb e u r hdr he' s hs s' hs' hst hobs
  have hy := h.2.2.2.2.1
  have hv (z) (hz : z ∈ w.interval t) := hlip w Y t hw (le_min_iff.mp hη).2 hy z hz p u
  have hv' (z) (hz : z ∈ w.interval t) : ‖Y.v z p-Y.v z u‖ ≤ L * td u p := by
    rw [td_comm]; exact hv z hz
  refine speed_interpolate hd hdr (td_le_one _ _) hL hA (norm_nonneg _) ?_ ?_
  · exact (norm_sub_le _ _).trans ((add_le_add (hv' s hs) (hv' s' hs')).trans_eq (by ring))
  obtain ⟨Z,a,ha',hZ,hY⟩ := h.2.2.2.2.2.1
  let g (j : Fin 2) (z : ℝ) := (Z j).v z p - (Z j).v z u
  have hseg (j : Fin 2) : ‖g j s - g j s'‖ ≤ A*midGap d r*(1-Real.log (midGap d r))^2 := by
    obtain ⟨hm,⟨e₀,he₀,heq⟩,hh⟩ := hZ j
    have hcount := hcnt w (Z j) t hw (le_min_iff.mp hη).1 (le_min_iff.mp hsm).1 hlen hm
    have hr := midGap_range hd hdr
    have hh' := constituent_near hy ha hL hM hv' hh hd hb hdr hs hs' hst (hobs.trans he')
    have hv₀ := hacc w t (Z j) hm.2.1 hcount hy.1.1 _ _ (in_range hs hs') min_le_max
      (midGap d r) ⟨hd.trans_le hr.1,hr.2.trans (td_le_one _ _)⟩ p u hh' e₀ ⟨he₀.1,he₀.2.trans he⟩ heq
    rcases le_total s s' with hs₀|hs₀
    · rwa [min_eq_left hs₀,max_eq_right hs₀] at hv₀
    · rw [norm_sub_rev]
      rwa [min_eq_right hs₀,max_eq_left hs₀] at hv₀
  convert segment_bound ha' (hseg 0) (hseg 1) using 2
  simp only [(hY s hs).2,(hY s' hs').2,Pi.add_apply,Pi.smul_apply,g,smul_sub]
  abel

end ColdSheet.Three.Geometry
