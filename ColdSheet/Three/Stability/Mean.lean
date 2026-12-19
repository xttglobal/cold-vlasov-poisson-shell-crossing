/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Stability.Weights
import ColdSheet.Three.Before.Periodic

/-! # Recovering translations from pairwise estimates

For an odd force the weighted acceleration has zero label average, by
switching the two labels before evaluating the time integral. -/
noncomputable section
open Set MeasureTheory Function
namespace ColdSheet.Three.Stability
open Sheet
variable {K : Field} {X Y : Sheet} {a t r T B : ℝ} {φ Γ χ : Potential} {ε e : ℝ}

private lemma odd_integral (hK : Continuous K) (ho : ∀ x, K (-x) = -K x)
    {Y : Field} (hY : Continuous Y) (c : ℝ) :
    (∫ p, ∫ q, c • K (Y q - Y p) ∂dq ∂dq) = 0 := by
  let f := fun p q => c • K (Y q - Y p)
  have hi : Integrable (uncurry f) (dq.prod dq) := by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_cube, Measure.prod_restrict]
    have hc : Continuous (uncurry f) :=
      (continuous_const (y := c)).smul (hK.comp ((hY.comp continuous_snd).sub (hY.comp continuous_fst)))
    exact hc.continuousOn.integrableOn_compact (isCompact_cube.prod isCompact_cube)
  apply Kernel.self_neg
  refine (integral_integral_swap hi).trans ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change (∫ p, c • K (Y q - Y p) ∂dq) = -∫ p, c • K (Y p - Y q) ∂dq
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change c • K (Y q - Y p) = -(c • K (Y p - Y q))
  rw [← neg_sub (Y p) (Y q),ho,smul_neg]

theorem weighted_mean (hK : Continuous K) (ho : ∀ x, K (-x) = -K x)
    (hx : Regularity X (Icc a t)) :
    (∫ q, weighted K X (Icc a t) (cut t r) q ∂dq) = 0 := by
  let f := fun (q : E) (z : ℝ × E) => cut t r z.1 • K (X.x z.1 q - X.x z.1 z.2)
  let S := cube ×ˢ (Icc a t ×ˢ cube)
  have hi : Integrable (uncurry f) (dq.prod (windowMeasure (Icc a t))) := by
    rw [window_restrict, ← Measure.restrict_eq_self_of_ae_mem ae_mem_cube]
    rw [Measure.prod_restrict]
    have h := regularity_continuousOn_x hx
    have h1 : ContinuousOn (fun z : E × ℝ × E => X.x z.2.1 z.1) S :=
      h.comp ((continuous_snd.fst.prodMk continuous_fst).continuousOn)
        (fun _ hz => ⟨hz.2.1,mem_univ _⟩)
    have h2 : ContinuousOn (fun z : E × ℝ × E => X.x z.2.1 z.2.2) S :=
      h.comp continuousOn_snd (fun _ hz => ⟨hz.2.1,mem_univ _⟩)
    have hc : ContinuousOn (uncurry f) S :=
      ((cut_lip t r).continuous.comp continuous_snd.fst).continuousOn.smul
        (hK.comp_continuousOn (h1.sub h2))
    exact hc.integrableOn_compact (isCompact_cube.prod (isCompact_Icc.prod isCompact_cube))
  unfold windowMeasure at hi
  refine (integral_integral_swap hi).trans ?_
  have hint : Integrable (fun z => ∫ q, f q z ∂dq) ((volume.restrict (Icc a t)).prod dq) :=
    hi.integral_prod_right
  rw [integral_prod _ hint]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact odd_integral hK ho (hx.2.1 s hs).continuous (cut t r s)

lemma displacement_mean (hK : Continuous K) (ho : ∀ x, K (-x) = -K x)
    (hx : Regularity X (Icc 0 T)) (he : SmoothSheet K φ X (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ q, X.x t q - (t • u₀ φ q + q) ∂dq) = 0 := by
  have hr := regularity_mono hx (Icc_subset_Icc_right ht.2)
  have heq := smooth_eq he (le_refl (0:ℝ)) ht.2
  refine Eq.trans (integral_congr_ae ?_) (weighted_mean (r := 0) hK ho hr)
  filter_upwards with q
  rw [primitive hK hr heq (left_mem_Icc.mpr ht.1),sub_zero,he.1.2,he.1.1,id_eq]

theorem position_of_pair (hg : IsGreen Γ K) (hχ : Mollifier χ) (hε : 0 < ε) (he : 0 < e)
    (hx : Regularity X (Icc 0 T)) (hy : Regularity Y (Icc 0 T))
    (hX : SoftSheet K χ e φ X T) (hY : SoftSheet K χ ε φ Y T) (ht : t ∈ Icc 0 T)
    (hp : ∀ p q, ‖pair X Y t p q‖ ≤ B) (p : E) : ‖Y.x t p - X.x t p‖ ≤ B := by
  have hs := softBounds hg hχ
  have h1 := displacement_mean (hs.1 _ he).continuous (Kernel.softened_neg hg hχ _) hx hX ht
  have h2 := displacement_mean (hs.1 _ hε).continuous (Kernel.softened_neg hg hχ _) hy hY ht
  have hcont : Continuous (u₀ φ) := by rw [← hX.1.2]; exact
    (hX.2.2.2.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun q => ⟨left_mem_Icc.mpr (ht.1.trans ht.2),mem_univ q⟩))
  have ha := (hcont.const_smul t).add continuous_id
  have hi : Integrable (fun q => X.x t q - (t • u₀ φ q + q)) dq :=
    integrable_dq_cont ((hx.2.1 t ht).continuous.sub ha)
  have hj : Integrable (fun q => Y.x t q - (t • u₀ φ q + q)) dq :=
    integrable_dq_cont ((hy.2.1 t ht).continuous.sub ha)
  have hd : Integrable (fun q => (Y.x t q - (t • u₀ φ q + q)) -
      (X.x t q - (t • u₀ φ q + q))) dq := hj.sub hi
  let d := Y.x t p - X.x t p
  have hm : (∫ q, pair X Y t p q ∂dq) = d := by
    have hp' (q) : pair X Y t p q = d - ((Y.x t q - (t • u₀ φ q + q)) -
        (X.x t q - (t • u₀ φ q + q))) := by unfold pair d; abel
    simp_rw [hp']
    rw [integral_sub (integrable_const d) hd, integral_sub hj hi, h1,h2]
    simp
  exact (congrArg norm hm.symm).le.trans (by
    simpa using norm_integral_le_of_norm_le_const (μ := dq) (f := pair X Y t p)
      (Filter.Eventually.of_forall (hp p)))

end ColdSheet.Three.Stability
