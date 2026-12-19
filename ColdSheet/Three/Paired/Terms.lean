/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Cell
import ColdSheet.Three.Paired.Result

/-! # The two localized summands and their periodic majorants -/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Geometry.Paired

variable {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
  {f : ℝ → ℝ} {t ε b B B' d M L : ℝ} {p q p' : E} {W : Potential}

def spot (χ : Potential) (ε : ℝ) (Y : Sheet) (U : ℝ → Field) (f : ℝ → ℝ)
    (W : Potential) (p q : E) (z : Z) :=
  bumpValue χ ε Y q z • (W z.2 • meanTerm Y U f p z)

lemma bump_eq (hy : MapClass X Y w t) {s : ℝ} (hs : s ∈ w.interval t)
    {u v : E} (hq : proj q = proj p) (hu : proj u = proj v) :
    bumpValue χ ε Y q (s,u) = bumpValue χ ε Y p (s,v) := by
  have hl := (hy.2.1.1 s hs).1
  exact (show Periodic3 (bump χ ε) from Kernel.periodic_per _) _ _
    (by rw [proj_sub,proj_sub,lift_td_eq hl hq,lift_td_eq hl hu])

lemma spot_periodic (h : LinearData K χ X Y U w f t ε b B B') (hW : Periodic3 W) (p q : E) :
    Spatial w t (spot χ ε Y U f W p q) := by
  intro s hs u v he
  have hy := h.2.2.2.2.1
  have ha : A Y s u = A Y s v := lift_deriv (hy.2.1.1 s hs).1 _ _ he
  have hu : U s u = U s v := by
    have hh := (h.2.2.2.2.2.2.2.1 s hs).1 u v
    have hpos := hy.2.2.2.1.trans_le (hy.2.2.2.2.2.2 s hs).1.1
    rw [(td_zero_iff _ _).mpr he,Real.zero_rpow hpos.ne',mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  simp only [spot,meanTerm,bump_eq (χ := χ) (ε := ε) (q := q) hy hs rfl he,hW _ _ he,ha,hu]

lemma spot_integrable (hχ : Mollifier χ) (he : ε ∈ Ioo (0:ℝ) (1/4))
    (h : LinearData K χ X Y U w f t ε b B B')
    (hR : ∀ s ∈ w.interval t, ∀ u, jac (A Y s u) = 0 → fderiv ℝ jac (A Y s u) ≠ 0)
    (hc : Continuous W) (hw : ∀ u, |W u| ≤ L) (p q : E) :
    Integrable (spot χ ε Y U f W p q) (winMeasure w t) := by
  obtain ⟨A,_,ha⟩ := bump_bound hχ
  have hw' : Integrable (fun z : Z => W z.2 • meanTerm Y U f p z) (winMeasure w t) :=
    (mean_integrable h hR p).bdd_smul L (hc.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Function.comp_apply,Real.norm_eq_abs]; exact hw _)
  have hb := bumpValue_integrable hχ he h.2.2.2.2.1 q
  exact hw'.bdd_smul (A/ε^3) hb.aestronglyMeasurable (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]; exact (ha ε he.1 _ _).1)

lemma spot_active {z : Z} (hχ : Mollifier χ) (he : 0 < ε)
    (h : spot χ ε Y U f W p q z ≠ 0) :
    W z.2 ≠ 0 ∧ td (Y.x z.1 z.2) (Y.x z.1 q) ≤ ε := by
  obtain ⟨A,_,ha⟩ := bump_bound hχ
  exact ⟨fun h0 => h (by rw [spot,h0,zero_smul,smul_zero]),
    (ha ε he _ _).2 fun h0 => h (by rw [spot,bumpValue,h0,zero_smul])⟩

lemma shift_split (hy : MapClass X Y w t) (hq : proj p' = proj q)
    (hs : ∀ u, W u ≠ 0 → 2*td p q < td u p) {z : Z} (hz : z.1 ∈ w.interval t) :
    W z.2 • shiftTerm χ ε Y U f p q z =
      spot χ ε Y U f W p p z - spot χ ε Y U f W p p' z := by
  by_cases hw : W z.2 = 0
  · simp only [spot,hw,zero_smul,smul_zero,sub_zero]
  have hm : z ∈ far p q := hs _ hw
  have hb : bumpValue χ ε Y p' z = bumpValue χ ε Y q z := bump_eq hy hz hq rfl
  rw [shiftTerm,indicator_of_mem hm,spot,spot,hb,sub_smul,smul_sub,
    smul_comm (W z.2),smul_comm (W z.2)]

lemma edge_eq (hy : MapClass X Y w t) {s : ℝ} (hs : s ∈ w.interval t)
    {u v : E} (hq : proj q = proj p) (hu : proj u = proj v) :
    edgeTerm χ ε Y w t f q d M (s,u) = edgeTerm χ ε Y w t f p d M (s,v) := by
  classical
  simp only [edgeTerm,indicator_apply,edgeRegion,mem_setOf_eq,td,hq,hu,
    bump_eq (χ := χ) (ε := ε) hy hs hq hu]

lemma edge_periodic (hy : MapClass X Y w t) (q : E) :
    Spatial w t (edgeTerm χ ε Y w t f q d M) :=
  fun _ hs _ _ he => edge_eq hy hs rfl he

lemma speed_periodic (hy : MapClass X Y w t) (p : E) :
    Spatial w t (speedTerm χ ε Y w t f p d) ∧ Spatial w t (speedWeightTerm χ ε Y w t f p d) := by
  classical
  constructor <;> intro s hs u v he <;>
    simp only [speedTerm,speedWeightTerm,indicator_apply,mem_setOf_eq,td,he,
      bump_eq (χ := χ) (ε := ε) (q := p) hy hs rfl he]

lemma speed_nonneg (hd : d ∈ Ioc (0:ℝ) 1) (p : E) (z : Z) :
    0 ≤ speedTerm χ ε Y w t f p d z ∧ 0 ≤ speedWeightTerm χ ε Y w t f p d z := by
  have hw : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  have hl : 0 ≤ 1 - Real.log d := sub_nonneg.mpr ((Real.log_nonpos hd.1.le hd.2).trans zero_le_one)
  have hd' (u : E) := div_nonneg hd.1.le (td_nonneg u p)
  refine ⟨indicator_nonneg (fun a _ => mul_nonneg (abs_nonneg _) ?_) z,
    indicator_nonneg (fun a _ => mul_nonneg (abs_nonneg _)
      (mul_nonneg (le_min hw (hd' _)) (Real.rpow_nonneg (td_nonneg _ _) _))) z⟩
  exact add_nonneg (powerWeight_nonneg _ _ _ hd.1.le)
    (mul_nonneg (mul_nonneg (powerWeight_nonneg _ _ _ (td_nonneg _ _))
      (Real.rpow_nonneg (hd' _) _)) hl)

end ColdSheet.Three.Geometry.Paired
