/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Maximal.Cloud
import ColdSheet.Three.Maximal.Energy
import ColdSheet.Three.Maximal.Projection
import ColdSheet.Three.Maximal.Smoothing

/-! # Transferring the projected field from the source to the observations -/
noncomputable section
open MeasureTheory Filter Function Set
open scoped ENNReal RealInnerProductSpace
namespace ColdSheet.Three.Weak
open Geometry

def response (K : Field) (χ : Potential) (X : Sheet) (μ : Measure Trajectory)
    (T : ℝ) (r : Trajectory → ℝ) (u : ℝ → Trajectory → E) (p : ℝ × E) : E :=
  ∫ γ, cloudForce K χ X T r u γ p ∂μ

variable {K : Field} {χ Γ : Potential} {X : Sheet} {μ : Measure Trajectory}
  [IsProbabilityMeasure μ] {κ T : ℝ} {r : Trajectory → ℝ} {u : ℝ → Trajectory → E}
  {m : Measure ℝ} [IsFiniteMeasure m] {A : ℝ≥0∞}

theorem measurable_response (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hw : Measurable r) (hu : Measurable (uncurry u)) (hκ : 0 < κ)
    (h : ∀ γ, κ ≤ r γ) : Measurable (response K χ X μ T r u) :=
  (measurable_cloudForce hg hχ hT hr hw hu hκ h).stronglyMeasurable.integral_prod_left'.measurable

private theorem mean_cloud (μ : Measure Trajectory) (b : Trajectory → ℝ)
    (v : Trajectory → E) (r : Trajectory → ℝ)
    (hp : ∀ i, 0 ≤ b i) (hb : ∀ i, ‖v i‖ ≤ r i) :
    ‖∫ i, b i • v i ∂μ‖ₑ^2 ≤ (∫⁻ i, ENNReal.ofReal (b i) * ENNReal.ofReal (r i) ∂μ)^2 := by
  apply pow_le_pow_left₀ bot_le _ 2
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun i => ?_)
  change ‖b i • v i‖ₑ ≤ _
  rw [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp i),ENNReal.ofReal_mul (hp i)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb i)) _

private theorem response_slice (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hw : Measurable r) (hu : Measurable (uncurry u)) (hκ : 0 < κ)
    (h : ∀ γ, r γ ∈ Icc κ (1/8)) (hb : ∀ s γ, ‖u s γ‖ ≤ r γ)
    (s : ℝ) :
    (∫⁻ z, ‖response K χ X μ T r u (s,z)‖ₑ^2 ∂dq) ≤
      ∫⁻ z, (spread μ (cloud χ X T r) (fun γ => ENNReal.ofReal (r γ)) (s,z))^2 ∂dq := by
  have hf := measurable_cloudForce hg hχ hT hr hw hu hκ (fun γ => (h γ).1)
  have hp γ := hκ.trans_le (h γ).1
  have hpos γ : r γ ∈ Ioo (0:ℝ) (1/4) := ⟨hp γ, (h γ).2.trans_lt (by norm_num)⟩
  let F := fun i z => cloudForce K χ X T r u i (s,z)
  let G := fun i z => bump χ (r i) (z-refPos X T s i) • u s i
  have hF : Measurable (uncurry F) :=
    hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hG : Measurable (uncurry G) :=
    (measurable_bump hχ (hw.comp measurable_fst) (measurable_snd.sub
      (((measurable_refPos hT hr).of_uncurry_left (x := s)).comp measurable_fst))).smul
      ((hu.of_uncurry_left (x := s)).comp measurable_fst)
  obtain ⟨C,_,h₁⟩ := soft_cloud_bound hg hχ hκ
  obtain ⟨D,_,h₂⟩ := bump_cloud_bound hχ hκ
  have hfb (i z) : ‖F i z‖ ≤ C := h₁ _ (h i) _ _ (hb s i)
  have hgb (i z) : ‖G i z‖ ≤ D := by
    unfold G
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((hb s i).trans
      ((h i).2.trans (by norm_num)))).trans (h₂ _ (h i).1 _)
  have horth (i j) : (∫ z, ⟪F i z,F j z+G j z⟫ ∂dq) = 0 :=
    soft_orthogonal hg hχ (hpos i) (hpos j) (refPos X T s i) (refPos X T s j) (u s i) (u s j)
  have hproj := projection_energy (F := F) (G := G) (ν := dq) μ hF hG hfb hgb horth
  refine hproj.trans (lintegral_mono fun z => ?_)
  exact mean_cloud μ (fun i => bump χ (r i) (z-refPos X T s i)) (u s) r
    (fun i => bump_nonnegative hχ (hp i) _) (hb s)

theorem response_energy (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hw : Measurable r) (hu : Measurable (uncurry u)) (hκ : 0 < κ)
    (h : ∀ γ, r γ ∈ Icc κ (1/8)) (hb : ∀ s γ, ‖u s γ‖ ≤ r γ)
    (ho : OverlapBound μ (m.prod dq) (cloud χ X T r) r A) :
    eLpNorm' (response K χ X μ T r u) 2 (m.prod dq) ≤
      (2*A)^(1/(2:ℝ)) * eLpNorm' r 2 μ := by
  have hc := measurable_cloud hχ hT hr hw
  have he := measurable_response (μ := μ) hg hχ hT hr hw hu hκ (fun γ => (h γ).1)
  let H := cloud χ X T r
  let f := fun γ => ENNReal.ofReal (r γ)
  have hm : Measurable (spread μ H f) := measurable_spread μ hc hw.ennreal_ofReal
  have hp γ := hκ.trans_le (h γ).1
  have hrow := spread_energy hc hw.ennreal_ofReal hw (fun x y hh =>
    (ENNReal.ofReal_le_ofReal_iff (hp x).le).mp hh) ho
  apply sqrt_energy
  rw [norm_sq_integral,norm_sq_integral]
  have heq (x) : ‖r x‖ₑ = ENNReal.ofReal (r x) := by
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_pos (hp x)]
  simp_rw [heq]
  refine le_trans ?_ hrow
  erw [lintegral_prod _ (he.enorm.pow_const (2:ℕ)).aemeasurable,
    lintegral_prod _ (hm.pow_const (2:ℕ)).aemeasurable]
  apply lintegral_mono
  intro s
  exact response_slice hg hχ hT hr hw hu hκ h hb s

def cloudSample (K : Field) (χ : Potential) (X : Sheet) (μ : Measure Trajectory)
    (m : Measure ℝ) (T κ : ℝ) (r : Trajectory → ℝ) (u : ℝ → Trajectory → E) :=
  sampleMean (m.prod dq) (cloud χ X T (fun _ => κ))
    (fun p => ‖response K χ X μ T r u p‖ₑ)

theorem cloudSample_norm (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hw : Measurable r) (hu : Measurable (uncurry u)) (hκ : 0 < κ)
    (h : ∀ γ, r γ ∈ Icc κ (1/8)) (hb : ∀ s γ, ‖u s γ‖ ≤ r γ)
    (ho : OverlapBound μ (m.prod dq) (cloud χ X T r) r A)
    (hk : OverlapBound μ (m.prod dq) (cloud χ X T (fun _ => κ)) (fun _ => κ) A) :
    eLpNorm' (cloudSample K χ X μ m T κ r u) 2 μ ≤ 2*A * eLpNorm' r 2 μ := by
  have hm := measurable_response (μ := μ) hg hχ hT hr hw hu hκ (fun γ => (h γ).1)
  have hc := measurable_cloud (w := fun _ => κ) hχ hT hr measurable_const
  have hfin : eLpNorm' (cloudSample K χ X μ m T κ r u) 2 μ ≠ ∞ := by
    obtain ⟨C,hC,h₁⟩ := soft_cloud_bound hg hχ hκ
    obtain ⟨D,hD,h₂⟩ := bump_cloud_bound hχ hκ
    let B := ENNReal.ofReal D * ENNReal.ofReal C * (m.prod dq) univ
    have h': eLpNorm' (cloudSample K χ X μ m T κ r u) 2 μ ≤
        eLpNorm' (fun _ : Trajectory => B) 2 μ := by
      apply eLpNorm'_mono_enorm_ae (by norm_num)
      refine Eventually.of_forall fun γ => ?_
      simp only [enorm_eq_self]
      refine le_trans (lintegral_mono fun p => ?_) (show
        (∫⁻ _ : ℝ × E, ENNReal.ofReal D * ENNReal.ofReal C ∂m.prod dq) ≤ B by
          simp [B,lintegral_const])
      apply mul_le_mul'
      · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h₂ _ le_rfl _))
      change ‖response K χ X μ T r u p‖ₑ ≤ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (bound_mean μ (fun i => h₁ _ (h i) _ _ (hb p.1 i)))
    rw [eLpNorm'_const_of_isProbabilityMeasure _ (by norm_num),enorm_eq_self] at h'
    exact ne_top_of_le_ne_top (by unfold B; finiteness) h'
  have hp := sample_norm hc hm.enorm hk hfin
  have he := response_energy hg hχ hT hr hw hu hκ h hb ho
  refine hp.trans ((mul_le_mul_right he _).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

end ColdSheet.Three.Weak
