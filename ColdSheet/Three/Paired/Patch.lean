/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Jacobian

/-! # Uniform inverse bounds on one fixed patch

The time difference is taken at the first source label. This lets the
scale be that of a single velocity chord, even when the two labels range
over different annuli. -/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Geometry.Paired

variable {K : Field} {φ : Potential} {X Y : Sheet} {τ t s r c δ R : ℝ}
  {w : Window} {i : Fin 3} {o p u : E}

lemma perturb {L L' : Mat} {W W' : E} (h : Good i c L W)
    (hl : ‖L'-L‖ ≤ c/2) (hw : ‖W'-W‖ ≤ c/2) : Good i (c/2) L' W' := by
  intro v a
  have hh := h v a
  unfold gauge at hh ⊢
  have hd := norm_sub_norm_le (L v + a • W) (L' v + a • W')
  rw [norm_sub_rev,show L' v + a • W' - (L v + a • W) = (L'-L) v + a • (W'-W) by
    rw [ContinuousLinearMap.sub_apply,smul_sub]; abel] at hd
  have h₁ := (L'-L).le_of_opNorm_le hl v
  have h₂ := mul_le_mul_of_nonneg_left hw (abs_nonneg a)
  have h₃ := norm_add_le ((L'-L) v) (a • (W'-W))
  rw [norm_smul,Real.norm_eq_abs] at h₃
  linarith only [hh,hd,h₁,h₂,h₃]

lemma inverse_algebra {L : Mat} {W x y z v : E} {a : ℝ} (hc : 0 < c)
    (hg : Good i c L W) (he : ‖x-y-a • W‖ ≤ c/2 * |a|)
    (hf : ‖y-z-L v‖ ≤ c/2 * ‖v‖) :
    ‖v‖ + |a| ≤ 4/c * max |v i| ‖x-z‖ := by
  have h := hg v a
  unfold gauge at h
  have hn := (norm_add_le _ _).trans (add_le_add he hf)
  rw [show x-y-a • W+(y-z-L v) = x-z-(L v+a • W) by abel,norm_sub_rev] at hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [h,hn,norm_sub_norm_le (L v+a • W) (x-z),
    le_max_left |v i| ‖x-z‖,le_max_right |v i| ‖x-z‖]

def domain (Y : Sheet) (w : Window) (t : ℝ) (o : E) (R δ : ℝ) (p : E) : Set Z :=
  {z | z.1 ∈ Ioo w.start t ∧ ‖z.2-o‖ < R ∧
    td (Y.x z.1 z.2) (Y.x z.1 p) < δ * td z.2 p}

def box (w : Window) (t : ℝ) (o : E) (R : ℝ) :=
  w.interval t ×ˢ closedBall o R

lemma domain_sub (Y : Sheet) (w : Window) (t : ℝ) (o : E) (R δ : ℝ) (p : E) :
    domain Y w t o R δ p ⊆ box w t o R := by
  intro z hz
  exact ⟨Ioo_subset_Icc_self hz.1,mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.2.1.le)⟩

lemma domain_pos (hδ : 0 < δ) {z : Z} (hz : z ∈ domain Y w t o R δ p) : 0 < td z.2 p :=
  pos_of_mul_pos_right ((td_nonneg _ _).trans_lt hz.2.2) hδ.le

lemma domain_open (hy : MapClass X Y w t) (o : E) (R δ : ℝ) (p : E) :
    IsOpen (domain Y w t o R δ p) := by
  let S := Ioo w.start t ×ˢ ball o R
  have hs : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hsub : S ⊆ w.interval t ×ˢ (univ : Set E) := prod_mono Ioo_subset_Icc_self (subset_univ _)
  have hx := regularity_continuousOn_x hy.2.1
  have hp : ContinuousOn (fun z : Z => Y.x z.1 p) S :=
    hx.comp (continuous_fst.prodMk continuous_const).continuousOn (fun z hz => ⟨(hsub hz).1,mem_univ _⟩)
  have hf : ContinuousOn (fun z : Z => td (Y.x z.1 z.2) (Y.x z.1 p)) S :=
    cont_td (hx.mono hsub) hp
  have hg : ContinuousOn (fun z : Z => δ * td z.2 p) S :=
    continuousOn_const.mul (cont_td continuous_snd.continuousOn (continuousOn_const (c:=p)))
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hS := hs.mem_nhds (show z ∈ S from ⟨hz.1,by rw [mem_ball,dist_eq_norm]; exact hz.2.1⟩)
  filter_upwards [hS,(hf.continuousAt hS).eventually_lt (hg.continuousAt hS) hz.2.2] with y hy₁ hy₂
  exact ⟨hy₁.1,by simpa only [mem_ball,dist_eq_norm] using hy₁.2,hy₂⟩

lemma near_endpoint (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hsm : w.C₀*w.h ≤ δ)
    (hs : s ∈ w.interval t) (hu : td (Y.x s u) (Y.x s p) ≤ δ * td u p) :
    td (X.x τ u) (X.x τ p) ≤ (δ+δ) * td u p := by
  obtain ⟨v,hv,he⟩ := nearest u p
  have h := td_gap_change (gap_close hτ hc hi hw hy hsm hs v p)
  rw [he,td,lift_td_eq (endpoint_periodic hτ hc hi).1 hv,td,lift_td_eq (hy.2.1.1 s hs).1 hv] at h
  rw [add_mul]
  exact h.trans (add_le_add hu le_rfl)

lemma near_velocity (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hη : w.η ≤ δ)
    (hs : s ∈ w.interval t) (hr : 0 < td u p) :
    ‖Y.v s u - Y.v s p - td u p • velocity X τ u p‖ ≤ δ * td u p := by
  have hper : Periodic3 (Y.v s-X.v τ) := fun a b he => by
    rw [Pi.sub_apply,Pi.sub_apply,(hy.2.1.1 s hs).2.1 _ _ he,(endpoint_periodic hτ hc hi).2 _ _ he]
  have h := periodic_lip hper (class_velocity hτ hc hi hw hy hs) u p
  rw [velocity,smul_inv_smul₀ hr.ne',show Y.v s u-Y.v s p-(X.v τ u-X.v τ p) =
    (Y.v s-X.v τ) u-(Y.v s-X.v τ) p by simp only [Pi.sub_apply]; abel]
  exact h.trans (mul_le_mul_of_nonneg_right hη hr.le)

lemma velocity_close (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (hw : w.τ = τ) (hy : MapClass X Y w t) (hη : w.η ≤ δ)
    (hs : s ∈ w.interval t) (hr : 0 < td u p) :
    ‖velocity Y s u p - velocity X τ u p‖ ≤ δ := by
  have h := near_velocity hτ hc hi hw hy hη hs hr
  rw [velocity,smul_inv_smul₀ hr.ne'] at h
  rw [velocity,velocity,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr,mul_comm]
  exact h

lemma inverse_in_box {L : Mat} {W : E} (hy : MapClass X Y w t) (hc : 0 < c)
    {z z' : Z} (hz : z ∈ box w t o R) (hz' : z' ∈ box w t o R) (hr : 0 < td z.2 p)
    (hg : Good i c L W)
    (hA : ∀ s ∈ w.interval t, ∀ x, ‖x-o‖ ≤ R → ‖A Y s x-L‖ ≤ c/2)
    (hv : ∀ a ∈ w.interval t, ‖Y.v a z.2-Y.v a p-td z.2 p • W‖ ≤ c/2 * td z.2 p) :
    ‖z.2-z'.2‖ + |z.1-z'.1| * td z.2 p ≤ 4/c * ‖chart i Y p z-chart i Y p z'‖ := by
  have he := gap_time hy hz.1 hz'.1 hr hv
  have hf := gap_space (q := p) hy hz'.1
    (show ‖z.2-o‖ ≤ R by simpa only [mem_closedBall,dist_eq_norm] using hz.2)
    (show ‖z'.2-o‖ ≤ R by simpa only [mem_closedBall,dist_eq_norm] using hz'.2)
    (hA _ hz'.1)
  have h := inverse_algebra hc hg he hf
  rw [abs_mul,abs_of_pos hr] at h
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact h

end ColdSheet.Three.Geometry.Paired
