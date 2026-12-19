/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Weights
import ColdSheet.Three.Track.Bounds
import ColdSheet.Three.Track.Tilt
import ColdSheet.Three.Track.Comparison

/-! Tracking up to a compression time on the common classical interval. -/
noncomputable section
open Set Real Filter
open scoped RealInnerProductSpace ContDiff
namespace ColdSheet.Three.Density.Track

variable {Γ φ : Potential} {K : Field} {X : Sheet} {U T δ c : ℝ}
  {i : Fin 3} {W D V B : ℝ → Field}

lemma floor_model {M : Mat} {w : E} {d κ g : ℝ} (hd : 0 < d)
    (hj : d ≤ M.toLinearMap.det) (hk : 2*κ ≤ d*c) (hc : 0 < c) (hg : 0 < g)
    (hw : c*g ≤ 1 - |w i|) (r : ℝ) (hr : |r| ≤ 1) :
    2*κ*g ≤ Geometry.jac (perturb i r M (M w)) := by
  rw [Geometry.jac,perturb_det]
  refine (mul_le_mul_of_nonneg_right hk hg.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hj (hw.trans (gap_le hr)) (mul_pos hc hg).le (hd.le.trans hj)

lemma next_to_model {M : ℝ} {P Q : Mat} (hb : ‖P‖ ≤ M) (he : ‖Q-P‖ ≤ 1) :
    ‖Q‖ ≤ 1+M := (norm_le_norm_sub_add Q P).trans (add_le_add he hb)

theorem follow (hg : IsGreen Γ K) (hφ : Datum φ) (hδ : 0 < δ)
    (hX : Classical K φ X (Ico 0 T)) (hu : U < T) (hU : 0 < U) (hc : 0 < c)
    (hW : ContDiffOn ℝ ∞ (Function.uncurry W) (Ico 0 T ×ˢ univ))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry B) (Ico 0 T ×ˢ univ))
    (hV : ContinuousOn (Function.uncurry V) (Ico 0 T ×ˢ univ))
    (hp : ∀ t ∈ Ico 0 T, Periodic3 (W t) ∧ Periodic3 (V t) ∧ Periodic3 (B t))
    (hinit : ∀ q, D 0 q = 0 ∧ V 0 q = (δ*(2*π)^2) • axes i)
    (hd : ∀ t ∈ Ioo 0 T, ∀ q, HasDerivAt (fun s => D s q) (V t q) t ∧
      HasDerivAt (fun s => V s q) (B t q) t)
    (hform : ∀ t ∈ Ico 0 T, ∀ q, D t q = A X t q (W t q) ∧
      ∃ m : E, (∀ v : E, ⟪m, A X t q v⟫ = v i) ∧
      B t q = fderiv ℝ (F K (X.x t)) q (W t q) + (W t q i / (J X t q * ‖m‖^2)) • m) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ l : ℕ in atTop, ∀ a ∈ Ioc 0 U,
      (∀ s ∈ Icc 0 a, ∀ q, c * (1/(log l)^2 + (a-s)) ≤ 1 - |W s q i|) →
      ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
      ∀ r ∈ Ico 0 S, r ≤ a → ∀ q, ‖A Y r q‖ ≤ M ∧ ‖DV Y r q‖ ≤ M ∧
        ∀ v : E, ‖A X r q (v + (cos (freq l * q i) * v i) • W r q) - A Y r q v‖ ≤
          1/(log l)^2 * ‖v‖ := by
  have hD : ContinuousOn (Function.uncurry D) (Ico 0 T ×ˢ univ) :=
    (hX.1.continuous_A.clm_apply hW.continuousOn).congr
      (fun z hz => (hform z.1 hz.1 z.2).1)
  have hper (s) (hs : s ∈ Ico 0 T) : Periodic3 (D s) := by
    intro p q he
    have ha : Periodic3 (A X s) := (hX.1.2.1 _ hs).1.periodic_deriv
    rw [(hform s hs p).1,(hform s hs q).1,ha p q he,(hp s hs).1 p q he]
  obtain ⟨M,hM,hm⟩ := wave_bounds hg hX hu hD hV hB (fun s hs => ⟨hper s hs,(hp s hs).2⟩)
  obtain ⟨d,hd₀,hd'⟩ := compact_floor hX hu
  let κ := min (d*c/2) (1/(1+U))
  have hk : 0 < κ := lt_min (by positivity) (by positivity)
  have hk' : 2*κ ≤ d*c := by linarith only [show κ ≤ d*c/2 from min_le_left _ _]
  have hkU : κ*(1+U) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 1+U)).mp (min_le_right _ _)
  have hm' := zero_lt_one.trans_le hM
  refine ⟨1+M,by positivity,?_⟩
  filter_upwards [comparison_weights hg hφ i hδ hM hk hU,eventually_datum hφ i δ,
    log_two_scale 1 one_pos] with l hweight hw hscale
  obtain ⟨hl,hη,hη',_,_⟩ := hscale
  intro a ha hgap S Y hY r hr hra q
  obtain ⟨u,z,hu',hz,henv,hcomp⟩ := hweight a ha
  have h₀ := henv 0 (left_mem_Icc.mpr ha.1.le)
  have hsU : Icc 0 a ⊆ Icc 0 U := Icc_subset_Icc_right ha.2
  have hsT : Icc 0 a ⊆ Ico 0 T := hsU.trans (Icc_subset_Ico_right hu)
  have hr' : r ∈ Icc 0 a := ⟨hr.1,hra⟩
  have hsub : Icc 0 r ⊆ Icc 0 a := Icc_subset_Icc_right hra
  have hclose := compare_model hφ hw hδ hl hX hY hr (hsT hr').2 hD hV hper hinit hd
    (hu'.mono hsub) (hz.mono hsub) h₀.1 h₀.2.2.1
    (fun s hs => (henv s (hsub (Ioo_subset_Icc_self hs))).2.2.2.2)
  have hfinal : ‖A Y r q - model i l (A X r) (D r) q‖ ≤ u r ∧
      ‖DV Y r q - model i l (DV X r) (V r) q‖ ≤ z r := by
    refine hclose ?_ q
    intro t ht htrack s hs p
    have hta : t ≤ a := ht.2.trans hra
    have hst : Ico 0 t ⊆ Icc 0 a := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hta)
    have hsa := hst (show s ∈ Ico 0 t from ⟨hs.1.le,hs.2⟩)
    have hxt := hsT hsa
    have hgap' : κ*(1/(log l)^2 + (a-s)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (add_le_add hη'
        ((sub_le_self a hs.1.le).trans ha.2)) hk.le).trans hkU
    obtain ⟨_,_,hacc,hb,hdb,hfa,hfb⟩ := hm s (hsU hsa) i l
    have hf := slice_smooth (f := fun t => F K (X.x t)) hX.1.smooth_force hxt
    have hb' := slice_smooth hB hxt
    refine hcomp (classical_prefix hY (ht.2.trans hr.2.le)) hta
      (fun s => model i l (A X s) (D s)) ?_ htrack s hs hgap'
      (model i l (accelDeriv K X s) (B s)) (test i l (F K (X.x s)) (B s))
      hacc ?_ (test_periodic (force_periodic hg.2.1 (hX.1.2.1 _ hxt).1) (hp s hxt).2.2)
      (test_smooth hf hb') (fun p => test_error (hf.differentiable (by simp))
        (hb'.differentiable (by simp)) hl p (hdb p)) (model_holder hm' hl hfa hfb hb) p
    · intro b hbt x
      have hba := hst hbt
      refine ⟨(hm b (hsU hba) i l).1 x,?_⟩
      rw [model,(hform b (hsT hba) x).1]
      exact floor_model hd₀ (hd' b (hsU hba) x) hk' hc
        (add_pos_of_pos_of_nonneg hη (sub_nonneg.mpr hba.2)) (hgap b hba x) _
        (abs_cos_le_one _)
    intro x
    obtain ⟨he,m,hmx,hbx⟩ := hform s hxt x
    rw [model,model,he,hbx]
    have hgx := (hgap s hsa x).trans (gap_le (r := waveCos i l x) (abs_cos_le_one _))
    exact tilt_zero hg (hX.1.2.1 _ hxt).1 (slice_smooth hX.1.2.2.1 hxt)
      (hX.2 _ hxt) x (W s x) m i hmx _ ((mul_pos hc
        (add_pos_of_pos_of_nonneg hη (sub_nonneg.mpr hsa.2))).trans_le hgx)
  have hb := hm r (hsU hr') i l
  have he := hfinal.1.trans (henv r hr').2.1
  refine ⟨next_to_model (hb.1 q) (he.trans hη'),
    next_to_model (hb.2.1 q) (hfinal.2.trans (henv r hr').2.2.2.1),?_⟩
  intro v
  have hh := ContinuousLinearMap.le_of_opNorm_le _ he v
  rw [ContinuousLinearMap.sub_apply,model,perturb_apply,(hform r (hsT hr') q).1,
    ← map_smul,← map_add,norm_sub_rev] at hh
  exact hh

end ColdSheet.Three.Density.Track
