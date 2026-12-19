/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Quadratic
import ColdSheet.Three.Weak.Estimates

/-! # Reduction of the positive row to one deterministic moving observer -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Limit

/-- The observer is Y, and all sources belong to the reference sheet.
Only the difference between the observer and the reference path at q is
controlled. No measure on trajectories occurs in the estimate. -/
def PathEstimate (X : Sheet) (T : ℝ) : Prop :=
  ∃ A L₀ : ℝ, 0 < A ∧ ∀ a t, 0 ≤ a → a ≤ t → t ≤ T →
  ∀ (q : E) (Y : ℝ → E) (r L : ℝ), Continuous Y → L₀ ≤ L → exp (-12*L) ≤ r →
  (∀ s ∈ Icc a t, ‖Y s - X.x s q‖ ≤ r) →
  (∀ s ∈ Icc a t, ∀ u ∈ Icc a t,
    ‖(Y s - X.x s q) - (Y u - X.x u q)‖ ≤ L^4 * r * |s-u|) →
  (∫⁻ s in Icc a t, ∫⁻ p, ENNReal.ofReal
      (rivalCost (exp (-12*L)) r (td (Y s) (X.x s p))) ∂dq) ≤
    ENNReal.ofReal A * ENNReal.ofReal (L * log L) * ENNReal.ofReal r

variable {K : Field} {g : Curve} {X : Sheet} {T a t L M D : ℝ}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ]

theorem measurable_rivalCost {α : Type*} [MeasurableSpace α] {d : α → ℝ}
    (κ r : ℝ) (hd : Measurable d) :
    Measurable (fun z => rivalCost κ r (d z)) :=
  Measurable.ite ((measurableSet_lt measurable_const hd).inter
    (measurableSet_le hd measurable_const)) (hd.pow_const 2).inv measurable_const

omit [IsProbabilityMeasure μ] in
private theorem rival_transfer {s : ℝ} (hr : Regularity X (Icc 0 T)) (hs : s ∈ Icc 0 T)
    (hl : μ.map (phase s) = g s) (hd : spatial (g s) ≤ ENNReal.ofReal M • spatial (law X s))
    (κ r : ℝ) (γ : Trajectory) :
    (∫⁻ η, ENNReal.ofReal (rivalCost κ r (torusDist (phase s γ).1 (phase s η).1)) ∂μ) ≤
      ENNReal.ofReal M * ∫⁻ p, ENNReal.ofReal (rivalCost κ r (td (pos γ s) (X.x s p))) ∂dq := by
  let f := fun y => ENNReal.ofReal (rivalCost κ r (torusDist (phase s γ).1 y))
  have hm : Measurable f := (measurable_rivalCost κ r
    (measurable_torusDist.of_uncurry_left (x := (phase s γ).1))).ennreal_ofReal
  have hx : Measurable (fun q => proj (X.x s q)) :=
    (continuous_proj.comp (hr.2.1 _ hs).continuous).measurable
  have h := lintegral_mono' hd (le_refl f)
  rw [lintegral_smul_measure,smul_eq_mul,spatial_path hl,spatial_law hr hs,
    lintegral_map hm (measurable_phase s).fst,lintegral_map hm hx] at h
  simpa only [f,td,proj_pos] using h

omit [IsProbabilityMeasure μ] in
private theorem pair_transfer {s : ℝ} (hr : Regularity X (Icc 0 T)) (hs : s ∈ Icc 0 T)
    (hl : μ.map (phase s) = g s) (hd : spatial (g s) ≤ ENNReal.ofReal M • spatial (law X s))
    (hq : μ.map label = dq) (L r : ℝ) (γ : Trajectory) :
    (∫⁻ η, ENNReal.ofReal (pairCharge X T L r s γ η) ∂μ) ≤
      (∫⁻ p, ENNReal.ofReal (refCost r (separation X T (label γ) (s,p))) ∂dq) +
      ENNReal.ofReal M * ∫⁻ p, ENNReal.ofReal
        (rivalCost (exp (-12*L)) r (td (pos γ s) (X.x s p))) ∂dq := by
  have hT := hs.1.trans hs.2
  have hm := (measurable_refCost r
    (separation_continuous hT hr (label γ)).measurable).ennreal_ofReal
  have hs' := hm.comp (measurable_const (a := s) |>.prodMk (measurable_id (α := E)))
  simp only [pairCharge,charge,ENNReal.ofReal_add (refCost_nonneg _ _) (rivalCost_nonneg _ _ _)]
  have hη : Measurable (fun η => ENNReal.ofReal (refCost r (td (refPos X T s γ) (refPos X T s η)))) := hs'.comp measurable_label
  rw [lintegral_add_left hη]
  refine add_le_add ?_ (rival_transfer hr hs hl hd _ _ γ)
  have h := lintegral_map (μ := μ) hs' measurable_label
  rw [hq] at h
  exact h.symm.le

private theorem observer_change (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (ht : t ≤ T) {γ : Trajectory} (hc : IntegralCurve K g T γ)
    (hL : 0 < L) {r : ℝ} (hw : radius X a t L γ ≤ r) :
    ∀ s ∈ Icc a t, ∀ u ∈ Icc a t,
      ‖(pos γ s - X.x s (label γ)) - (pos γ u - X.x u (label γ))‖ ≤ L^4 * r * |s-u| := by
  have hsub := Icc_subset_Icc ha ht
  let Q := fun s => pos γ s - X.x s (label γ)
  have hQ : ∀ s ∈ Icc a t, HasDerivWithinAt Q (gap X s γ) (Icc a t) s := fun s hs =>
    ((hc.2 _ (hsub hs)).1.sub ((hr.1 _ (hsub hs)).2.2 (label γ))).mono hsub
  intro s hs u hu
  have hb : ∀ s ∈ Icc a t, ‖gap X s γ‖ ≤ L^4 * r := fun _ h =>
    (radius_velocity hr.2.2.2 ha ht h hL γ).trans (mul_le_mul_of_nonneg_left hw (by positivity))
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a t).norm_image_sub_le_of_norm_hasDerivWithin_le hQ hb hu hs

theorem row_of_path (hr : Regularity X (Icc 0 T)) (hD : 0 ≤ D)
    (hc : BallCount X (Icc 0 T) D) (hpath : PathEstimate X T) :
    RowEstimate K X T := by
  obtain ⟨A,L₀,hA,hpath'⟩ := hpath
  intro g M hM hd μ hμ hl hcurves hq
  refine ⟨1,one_pos,?_⟩
  intro a b ha _hab hb _hlen hag
  have hC := refConstant_nonneg hD
  refine ⟨refConstant D + M*A,max L₀ (exp 1),add_pos_of_nonneg_of_pos hC (mul_pos hM hA),?_⟩
  intro L hL t ht
  have hle := (le_max_right _ _).trans hL
  have hp := (exp_pos 1).trans_le hle
  have htT := ht.2.trans hb
  have hsub := Icc_subset_Icc ha htT
  have hT := ha.trans (ht.1.trans htT)
  filter_upwards [hag,hcurves] with γ hγ₀ hγ
  intro r hw
  have hk := (radius_floor _ _ _ _ _).trans hw
  have h₁ := hpath' a t ha ht.1 htT (label γ) (pos γ) r L
    ((γ.property.fst.sub continuous_const).add continuous_const) ((le_max_left _ _).trans hL) hk
    (fun _ hs => (radius_displacement hr hγ hγ₀ ha htT hs L).trans hw)
    (observer_change hr ha htT hγ hp hw)
  have hm := (separation_continuous hT hr (label γ)).measurable
  have h₂ := quadratic_bound hm (fun _ => td_nonneg _ _) (fun _ => td_le_one _ _) hD
    (separation_count hc (label γ)) hle hk
  have hm' := (measurable_refCost r hm).ennreal_ofReal
  rw [labelsTime,lintegral_prod _ hm'.aemeasurable] at h₂
  have h₃ := (lintegral_mono_set (μ := volume) hsub).trans h₂
  have hcharge := (measurable_pairCharge hT hr L (measurable_fst (β := Trajectory))
    (measurable_const (a := r)) (measurable_const (a := γ)) measurable_snd).ennreal_ofReal
  unfold budget
  rw [← lintegral_lintegral_swap (f := fun s η => ENNReal.ofReal (pairCharge X T L r s γ η))
    hcharge.aemeasurable]
  have h := lintegral_mono_ae ((ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := t))).and
    (ae_restrict_of_ae_restrict_of_subset hsub hd) |>.mono fun s hs =>
    pair_transfer hr (hsub hs.1) (hl _ (hsub hs.1)) hs.2 hq L r γ)
  rw [lintegral_add_left (hm'.lintegral_prod_right' (ν := dq)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  refine h.trans ((add_le_add h₃ (mul_le_mul_right h₁ _)).trans_eq ?_)
  rw [ENNReal.ofReal_add hC (mul_pos hM hA).le,ENNReal.ofReal_mul hM.le]
  simp only [add_mul,mul_assoc]

end ColdSheet.Three.Weak
