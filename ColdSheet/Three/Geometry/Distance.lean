/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Fibre

/-! # Metric estimates on the quotient by choosing a nearest lift -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry

def wrap (p : E) : E := WithLp.toLp 2 fun i => p i - (round (p i) : ℝ)

lemma proj_wrap (p : E) : proj (wrap p) = proj p := by
  funext i
  change ((p i - (round (p i) : ℝ) : ℝ) : UnitAddCircle) = (p i : UnitAddCircle)
  rw [AddCircle.coe_sub]
  have hr : ((round (p i) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨round (p i), by rw [zsmul_eq_mul,mul_one]⟩
  rw [hr, sub_zero]

lemma norm_wrap (x y : E) : ‖wrap (x-y)‖ = td x y := by
  rw [EuclideanSpace.norm_eq]
  unfold td torusDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,dist_eq_norm]
  change |(x i - y i) - round (x i - y i)| ^ 2 =
    ‖(x i : UnitAddCircle) - (y i : UnitAddCircle)‖ ^ 2
  rw [← AddCircle.coe_sub,UnitAddCircle.norm_eq]

lemma nearest (x y : E) : ∃ z : E, proj z = proj x ∧ ‖z-y‖ = td x y := by
  refine ⟨wrap (x-y) + y,?_,?_⟩
  · rw [proj_add,proj_wrap,proj_sub,sub_add_cancel]
  · rw [add_sub_cancel_right,norm_wrap]

lemma td_zero_iff (x y : E) : td x y = 0 ↔ proj x = proj y := by
  obtain ⟨z,hz,h⟩ := nearest x y
  constructor
  · intro he
    have hzy := sub_eq_zero.mp (norm_eq_zero.mp (h.trans he))
    exact hz.symm.trans (congrArg proj hzy)
  · intro he
    simp [td,torusDist,he]

lemma td_comm (x y : E) : td x y = td y x := by
  unfold td torusDist
  simp_rw [dist_comm (proj x _) (proj y _)]

lemma td_triangle (x y z : E) : td x z ≤ td x y + td y z := by
  obtain ⟨p,hp,hxy⟩ := nearest x y
  obtain ⟨q,hq,hzy⟩ := nearest z y
  have h := (td_le_norm_sub p q).trans (norm_sub_le_norm_sub_add_norm_sub p y q)
  rw [hxy, norm_sub_rev y q, hzy, td_comm z y] at h
  unfold td at h
  rw [hp,hq] at h
  exact h

lemma td_norm_sub (x y : E) (h : ‖x-y‖ ≤ 1/2) : td x y = ‖x-y‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold td torusDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_eq_norm]
  change ‖(x i : UnitAddCircle) - (y i : UnitAddCircle)‖ ^ 2 = ‖x i - y i‖ ^ 2
  have hb := (PiLp.norm_apply_le (x-y) i).trans h
  rw [← AddCircle.coe_sub, Real.norm_eq_abs]
  have hb' : |x i - y i| ≤ |(1:ℝ)|/2 := by
    rw [abs_one, ← Real.norm_eq_abs]
    exact hb
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr hb']

lemma continuous_td : Continuous (fun z : E × E => td z.1 z.2) := by
  unfold td torusDist
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => ?_)
  exact (((continuous_apply i).comp (continuous_proj.comp continuous_fst)).dist
    ((continuous_apply i).comp (continuous_proj.comp continuous_snd))).pow 2

lemma lift_td_eq {f : Field} (hf : Lift f) {p p' : E} (he : proj p = proj p') :
    proj (f p) = proj (f p') := by
  have h : proj (f p - p) = proj (f p' - p') := congrArg proj (hf p p' he)
  rw [proj_sub, proj_sub, he] at h
  exact sub_left_inj.mp h

lemma lift_td_lip {f : Field} (hf : Lift f) {C : ℝ}
    (h : ∀ p q, ‖f p - f q‖ ≤ C * ‖p-q‖) (p q : E) :
    td (f p) (f q) ≤ C * td p q := by
  obtain ⟨p',he,hn⟩ := nearest p q
  have h' := (td_le_norm_sub _ _).trans (h p' q)
  rw [hn] at h'
  unfold td at h'
  rw [lift_td_eq hf he] at h'
  exact h'

lemma periodic_lip {G : Type*} [NormedAddCommGroup G] {f : E → G} (hf : Periodic3 f)
    {C : ℝ} (h : ∀ p q, ‖f p - f q‖ ≤ C * ‖p-q‖) (p q : E) :
    ‖f p - f q‖ ≤ C * td p q := by
  obtain ⟨p',he,hn⟩ := nearest p q
  have h' := h p' q
  rwa [hn, hf _ _ he] at h'

end ColdSheet.Three.Geometry
