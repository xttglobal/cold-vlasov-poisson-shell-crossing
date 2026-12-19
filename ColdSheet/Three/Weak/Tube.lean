/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.TraceSum

/-! # Tube volume criterion for the path estimate -/
noncomputable section
open Set MeasureTheory Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def tube (X : Sheet) (Y : ℝ → E) (I : Set ℝ) (b : ℝ) :=
  {z : ℝ × E | z.1 ∈ I ∧ td (Y z.1) (X.x z.1 z.2) ≤ b}

abbrev windowVol (a t : ℝ) := (volume.restrict (Icc a t)).prod dq

def TubeCount (X : Sheet) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a t, 0 ≤ a → a ≤ t → t ≤ T →
  ∀ (q : E) (Y : ℝ → E) (r L : ℝ), Continuous Y → exp 1 ≤ L → exp (-12*L) ≤ r →
  (∀ s ∈ Icc a t, ‖Y s - X.x s q‖ ≤ r) →
  (∀ s ∈ Icc a t, ∀ u ∈ Icc a t,
    ‖(Y s - X.x s q) - (Y u - X.x u q)‖ ≤ L^4 * r * |s-u|) →
  ∀ b ∈ Ioc (0:ℝ) (10*r), (windowVol a t).real (tube X Y (Icc a t) b) ≤
    C*b^2*(r*log L + L*b)

theorem path_of_tube {X : Sheet} {T : ℝ} (hr : Regularity X (Icc 0 T))
    (hc : TubeCount X T) : PathEstimate X T := by
  obtain ⟨C,hC,h⟩ := hc
  have := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨4*C*(21 + 12/log 2),exp 1,by positivity,?_⟩
  intro a t ha hat ht q Y r L hY hL hk hpos hvel
  have hT := ha.trans (hat.trans ht)
  let d := fun z : ℝ × E => td (Y z.1) (X.x (clampTime T z.1) z.2)
  have hm : Measurable d := (Geometry.continuous_td.comp
    ((hY.comp continuous_fst).prodMk (continuous_on_clamp hT (regularity_continuousOn_x hr)))).measurable
  have hh (b : ℝ) (hb : b ∈ Ioc (0:ℝ) (10*r)) :
      (windowVol a t).real {z | d z ≤ b} ≤ C*b^2*(r*log L + L*b) := by
    refine le_trans (le_of_eq ?_) (h a t ha hat ht q Y r L hY hL hk hpos hvel b hb)
    apply measureReal_congr
    have he : ∀ᵐ z ∂windowVol a t, z.1 ∈ Icc a t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [he] with z hz
    change (td (Y z.1) (X.x (clampTime T z.1) z.2) ≤ b) = (z.1 ∈ Icc a t ∧ td (Y z.1) (X.x z.1 z.2) ≤ b)
    rw [clamp_eq (Icc_subset_Icc ha ht hz),and_iff_right hz]
  have hu := trace_bound hm (fun _ => td_le_one _ _) hC hL hk hh
  rw [windowVol,lintegral_prod _ (measurable_rivalCost _ _ hm).ennreal_ofReal.aemeasurable] at hu
  refine le_trans (le_of_eq ?_) hu
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp only [d,clamp_eq (Icc_subset_Icc ha ht hs)]

end ColdSheet.Three.Weak
