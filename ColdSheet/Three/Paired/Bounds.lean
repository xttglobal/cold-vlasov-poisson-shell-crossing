/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Patch

/-! # A chart valid for every observation and every admissible sheet -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ColdSheet.Three.Geometry.Paired

def Bounds (i : Fin 3) (Y : Sheet) (w : Window) (t : ℝ) (o : E) (R δ c D : ℝ) : Prop :=
  ∀ (p : E) (z : Z), z ∈ domain Y w t o R δ p →
    Good i c (A Y z.1 z.2) (velocity Y z.1 z.2 p) ∧ ∀ z' ∈ box w t o R,
      ‖z.2-z'.2‖ + |z.1-z'.1| * td z.2 p ≤ D * ‖chart i Y p z-chart i Y p z'‖

variable {K : Field} {φ : Potential} {X Y : Sheet} {τ t c δ R D : ℝ}
  {w : Window} {i : Fin 3} {o p : E}

theorem make_bounds (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ)
    (o : E) : ∃ (i : Fin 3) (R δ c D : ℝ), 0 < R ∧ R ≤ 1/4 ∧
      0 < δ ∧ 0 < c ∧ 0 < D ∧ ∀ (w : Window) (Y : Sheet) (t : ℝ),
      w.τ = τ → w.η ≤ δ → w.C₀*w.h ≤ δ → MapClass X Y w t → Bounds i Y w t o R δ c D := by
  obtain ⟨i,b,hb,hg⟩ := chart_rank hτ hc hi o
  obtain ⟨a,ha,hA⟩ := uniform_cont_A hτ hi (show 0 < b/4 by positivity)
  let R := min (1/4) (min a b)
  let δ := b/4
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨i,R,δ,b/2,4/b,by unfold R; positivity,min_le_left _ _,hδ,half_pos hb,
    by positivity,?_⟩
  intro w Y t hw hη hsm hy p z hz
  have hbox := domain_sub Y w t o R δ p hz
  have hr := domain_pos hδ hz
  have hh := near_endpoint hτ hc hi hw hy hsm hbox.1 hz.2.2.le
  have hgood : Good i b (A X τ o) (velocity X τ z.2 p) :=
    hg _ _ hr (hh.trans (mul_le_mul_of_nonneg_right (by unfold δ; linarith only [hb]) hr.le))
      ((td_le_norm_sub _ _).trans (hz.2.1.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hclose (s) (hs : s ∈ w.interval t) (x) (hx : ‖x-o‖ ≤ R) :
      ‖A Y s x - A X τ o‖ ≤ b/2 := by
    have h₁ : ‖A Y s x - A X τ x‖ ≤ b/4 := (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((class_close hτ hc hi hw hy hs x).trans hsm)
    have h₂ := hA x o (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A X τ x) _).trans
      ((add_le_add h₁ h₂).trans_eq (by ring))
  have hη' : w.η ≤ b/2 := hη.trans (by unfold δ; linarith only [hb])
  refine ⟨perturb hgood (hclose _ hbox.1 _ hz.2.1.le)
    (velocity_close hτ hc hi hw hy hη' hbox.1 hr),?_⟩
  intro z' hz'
  exact inverse_in_box hy hb hbox hz' hr hgood hclose
    (fun a ha => near_velocity hτ hc hi hw hy hη' ha hr)

lemma Bounds.injOn (h : Bounds i Y w t o R δ c D) (hδ : 0 < δ) (p : E) :
    InjOn (chart i Y p) (domain Y w t o R δ p) := by
  intro z hz z' hz' he
  have hd := (h p z hz).2 z' (domain_sub _ _ _ _ _ _ _ hz')
  rw [he,sub_self,norm_zero,mul_zero] at hd
  have hr := domain_pos hδ hz
  have ha := abs_nonneg (z.1-z'.1)
  have hn := norm_nonneg (z.2-z'.2)
  have hu := sub_eq_zero.mp (norm_eq_zero.mp (by
    linarith only [hd,hn,mul_nonneg ha hr.le] : ‖z.2-z'.2‖ = 0))
  have ht := nonpos_of_mul_nonpos_left
    (show |z.1-z'.1| * td z.2 p ≤ 0 by linarith only [hd,hn]) hr
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht ha))) hu

lemma Bounds.det_pos (h : Bounds i Y w t o R δ c D) (hδ : 0 < δ) (hc : 0 < c)
    (p : E) (z : Z) (hz : z ∈ domain Y w t o R δ p) :
    0 < det (derivative i Y p z) := by
  have hr := domain_pos hδ hz
  have hinj := (h p z hz).1.raw hc hr
  rw [velocity,smul_inv_smul₀ hr.ne'] at hinj
  exact det_pos_iff.mpr hinj

lemma Bounds.open_at (h : Bounds i Y w t o R δ c D) (hδ : 0 < δ) (hc : 0 < c)
    (hy : MapClass X Y w t) (p : E) (z : Z) (hz : z ∈ domain Y w t o R δ p) :
    chart i Y p '' domain Y w t o R δ p ∈ 𝓝 (chart i Y p z) := by
  rw [← chart_open hy z hz.1 (det_pos_iff.mp (h.det_pos hδ hc p z hz))]
  exact image_mem_map ((domain_open hy _ _ _ _).mem_nhds hz)

end ColdSheet.Three.Geometry.Paired
