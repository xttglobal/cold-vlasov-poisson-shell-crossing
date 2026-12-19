/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Clip
import ColdSheet.Three.Maximal.Response
import ColdSheet.Three.Maximal.AverageCost
import ColdSheet.Three.Primitive.Split
import ColdSheet.Three.Primitive.Separate

noncomputable section
open MeasureTheory Filter Set Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak
open Geometry

def sampleDensity (K : Field) (χ : Potential) (X : Sheet) (μ : Measure Trajectory)
    (T a t L : ℝ) (γ : Trajectory) (p : ℝ × E) : ℝ≥0∞ :=
  cloud χ X T (fun _ => exp (-12*L)) γ p *
    ‖response K χ X μ T (width X a t L) (clipped X T a t L) p‖ₑ

def sampled (K : Field) (χ : Potential) (X : Sheet) (μ : Measure Trajectory)
    (T a t L : ℝ) :=
  cloudSample K χ X μ (volume.restrict (Icc a t)) T (exp (-12*L))
    (width X a t L) (clipped X T a t L)

variable {K : Field} {χ Γ : Potential} {X : Sheet} {g : Curve}
  {μ : Measure Trajectory} [IsProbabilityMeasure μ] {T a t L s D : ℝ}

theorem measurable_sampleDensity (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (hL : exp (-12*L) ≤ 1/8) : Measurable (uncurry (sampleDensity K χ X μ T a t L)) := by
  have hT := ha.trans (hat.trans ht)
  have hm := measurable_response (μ := μ) hg hχ hT hr (measurable_width hr ha hat ht L)
    (measurable_clipped hr ha hat ht L) (exp_pos (-12*L)) (fun γ => (width_range X a t hL γ).1)
  exact (measurable_cloud (w := fun _ => exp (-12*L)) hχ hT hr measurable_const).mul
    (hm.enorm.comp measurable_snd)

private theorem hard_clip_bound (hg : IsGreen Γ K) (hL : exp (-12*L) ≤ 1/8)
    (X : Sheet) (T a t s : ℝ) (γ : Trajectory) :
    ∃ C : ℝ, ∀ η, ‖hard K (width X a t L η) (refPair X T s γ η)
        (clipped X T a t L s η)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hard_size hg
  refine ⟨C/(exp (-12*L))^3, fun η => ?_⟩
  have hw := width_range X a t hL η
  have hu := (clipped_le X T a t L s η).trans (hw.2.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  refine ((hard K _ _).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_)
  exact (h _ (width_pos X a t L η) _).trans (div_le_div_of_nonneg_left hC.le
    (pow_pos (exp_pos _) _) (pow_le_pow_left₀ (exp_pos _).le hw.1 _))

private theorem measurable_hard_clip (K : Field) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (L s : ℝ) (γ : Trajectory) :
    Measurable (fun η => hard K (width X a t L η) (refPair X T s γ η)
      (clipped X T a t L s η)) := by
  simp_rw [hard_apply]
  have hx := (measurable_refPos (ha.trans (hat.trans ht)) hr).of_uncurry_left (x := s)
  have hz : Measurable (refPair X T s γ) := measurable_const.sub hx
  exact measurable_linear K hz ((measurable_clipped hr ha hat ht L).of_uncurry_left (x := s))
    (measurable_width hr ha hat ht L)

private theorem cloud_slice_data (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hr : Regularity X (Icc 0 T)) (hT : 0 ≤ T) (s : ℝ) {κ : ℝ}
    {w : Trajectory → ℝ} {u : ℝ → Trajectory → E} (hw : Measurable w)
    (hu : Measurable (uncurry u)) (hκ : 0 < κ) (h : ∀ γ, w γ ∈ Icc κ (1/8))
    (hv : ∀ γ, ‖u s γ‖ ≤ w γ) :
    let H := fun η z => cloudForce K χ X T w u η (s,z)
    Measurable (uncurry H) ∧ ∃ B, ∀ η z, ‖H η z‖ ≤ B := by
  intro H
  have hm := measurable_cloudForce hg hχ hT hr hw hu hκ (fun η => (h η).1)
  have hm' : Measurable (uncurry H) :=
    hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  obtain ⟨B,_,hB⟩ := soft_cloud_bound hg hχ hκ
  have hb (η z) : ‖H η z‖ ≤ B := hB (w η) (h η) (z-refPos X T s η) (u s η) (hv η)
  exact ⟨hm',B,hb⟩

private theorem average_slice (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hr : Regularity X (Icc 0 T)) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T)
    (hL : exp (-12*L) ≤ 1/8) (s : ℝ) (γ : Trajectory) (e : Trajectory → ℝ≥0∞)
    (he : ∀ᵐ η ∂μ, ‖hard K (width X a t L η) (refPair X T s γ η) (clipped X T a t L s η) -
        ∫ z, bump χ (exp (-12*L)) (z-refPos X T s γ) • cloudForce K χ X T
          (width X a t L) (clipped X T a t L) η (s,z) ∂dq‖ₑ ≤ e η) :
    ‖∫ η, hard K (width X a t L η) (refPair X T s γ η) (clipped X T a t L s η) ∂μ‖ₑ ≤
      (∫⁻ z, sampleDensity K χ X μ T a t L γ (s,z) ∂dq) + ∫⁻ η, e η ∂μ := by
  let w := width X a t L
  let u := clipped X T a t L
  let κ := exp (-12*L)
  let b := fun z => bump χ κ (z-refPos X T s γ)
  let F := fun η => hard K (w η) (refPair X T s γ η) (u s η)
  let H := fun η z => cloudForce K χ X T w u η (s,z)
  have hκ : 0 < κ := exp_pos _
  have hF : Measurable F := measurable_hard_clip K hr ha hat ht L s γ
  have hb : Measurable b := measurable_bump hχ measurable_const (measurable_id.sub measurable_const)
  obtain ⟨A,h₁⟩ := hard_clip_bound hg hL X T a t s γ
  obtain ⟨hH,B,h₂⟩ := cloud_slice_data hg hχ hr (ha.trans (hat.trans ht)) s
    (measurable_width hr ha hat ht L) (measurable_clipped hr ha hat ht L)
    hκ (width_range X a t hL) (clipped_le X T a t L s)
  obtain ⟨C,_,h₃⟩ := bump_cloud_bound hχ hκ
  have hbound (z) : |b z| ≤ C := h₃ κ le_rfl (z-refPos X T s γ)
  have hpos (z) : 0 ≤ b z := bump_nonnegative hχ hκ (z-refPos X T s γ)
  exact average_cost (μ := μ) (A := A) (B := B) (C := C) (e := e)
    (F := F) (H := H) (b := b) hF h₁ hH h₂ hb hbound hpos he

theorem source_slice (hg : IsGreen Γ K) (hχ : Mollifier χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Sheet} {T a t L s : ℝ} {μ : Measure Trajectory},
    IsProbabilityMeasure μ → Regularity X (Icc 0 T) → 0 ≤ a → a ≤ t → t ≤ T →
    exp (-12*L) ≤ 1/8 → (∀ᵐ η ∂μ, ‖offset X T s η‖ ≤ radius X a t L η) →
    ∀ γ, (∀ᵐ η ∂μ, 0 < td (refPair X T s γ η) 0) →
    ‖sourceField K X μ T a t L s γ‖ₑ ≤
      (∫⁻ z, sampleDensity K χ X μ T a t L γ (s,z) ∂dq) +
        ENNReal.ofReal C * ∫⁻ η, weight X T a t L s γ η ∂μ := by
  obtain ⟨C,hC,herr⟩ := clip_error hg hχ
  refine ⟨C,hC,?_⟩
  intro X T a t L s μ hμ hr ha hat ht hL hv γ hd
  let F := fun η => hard K (width X a t L η) (refPair X T s γ η) (clipped X T a t L s η)
  have heq : sourceField K X μ T a t L s γ = ∫ η, F η ∂μ := by
    apply integral_congr_ae
    exact hv.mono fun η hη => hard_clip K hη (refPair X T s γ η)
  rw [heq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact average_slice hg hχ hr ha hat ht hL s γ
    (fun η => ENNReal.ofReal C * weight X T a t L s γ η)
    (hd.mono fun η hη => herr X T a t L hL s γ η hη)

theorem source_total (hg : IsGreen Γ K) (hχ : Mollifier χ) (hr : Regularity X (Icc 0 T))
    (hT : 0 < T) (hD : 0 < D) (hb : BallCount X (Icc 0 T) D) (hl : μ.map label = dq)
    (hc : ∀ᵐ γ ∂μ, IntegralCurve K g T γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a t L, 0 ≤ a → a ≤ t → t ≤ T → exp (-12*L) ≤ 1/8 →
      (∀ᵐ γ ∂μ, Agree X a γ) → ∀ γ,
      (∫⁻ s in Icc a t, ‖sourceField K X μ T a t L s γ‖ₑ) ≤
        sampled K χ X μ T a t L γ +
          ENNReal.ofReal C * pairTotal μ (budget X T a t L) (radius X a t L) γ := by
  obtain ⟨C,hC,he⟩ := source_slice hg hχ
  refine ⟨C,hC,?_⟩
  intro a t L ha hat ht hL hag γ
  have hm : Measurable (sampleDensity K χ X μ T a t L γ) :=
    (measurable_sampleDensity hg hχ hr ha hat ht hL).of_uncurry_left
  have hp := refPair_pos hT hD hb hr μ hl ha hat ht γ
  have hq : ∀ᵐ s ∂volume.restrict (Icc a t), ‖sourceField K X μ T a t L s γ‖ₑ ≤
      (∫⁻ z, sampleDensity K χ X μ T a t L γ (s,z) ∂dq) +
        ENNReal.ofReal C * ∫⁻ η, weight X T a t L s γ η ∂μ := by
    filter_upwards [hp,ae_restrict_mem measurableSet_Icc] with s hs hs'
    exact he inferInstance hr ha hat ht hL
      ((hc.and hag).mono fun η hη => offset_bound hr ha ht hη.1 hη.2 hs' L) γ hs
  refine (lintegral_mono_ae hq).trans_eq ?_
  rw [lintegral_add_left (f := fun s => ∫⁻ z, sampleDensity K χ X μ T a t L γ (s,z) ∂dq)
    hm.lintegral_prod_right',lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun s η => weight X T a t L s γ η)
      (measurable_weight hr ha hat ht L γ).aemeasurable]
  exact congrArg (fun x => x + ENNReal.ofReal C *
    pairTotal μ (budget X T a t L) (radius X a t L) γ) (lintegral_prod _ hm.aemeasurable).symm

end ColdSheet.Three.Weak
