/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Tracking
import ColdSheet.Three.Density.TidalLog
import ColdSheet.Three.Density.Horizon
import ColdSheet.Three.Density.Interpolate

/-! # The last wave interval from a compressed label

Only the determinant and its first time derivative at one label are used
to bound the length of every remaining classical interval. -/
noncomputable section
open Set Real Filter ColdSheet.Rank2
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

variable {Γ φ : Potential} {K : Field} {Y : Sheet} {a T t M L B κ e : ℝ}

lemma horizon_arithmetic {J θ : ℝ} (hm : 0 < M) (hl : 0 < L)
    (hlarge : 2 * √3 * M^2 < L^2)
    (hj : 0 < J) (hu : J ≤ M / L^2) (hd : J*θ ≤ -(1/M)) :
    θ < -(√3 + 3/(6*M^2/L^2)) := by
  have h₁ : θ < 0 := neg_of_mul_neg_right (hd.trans_lt (neg_neg_of_pos (one_div_pos.mpr hm))) hj.le
  have h₂ := (mul_le_mul_of_nonpos_right hu h₁.le).trans hd
  have h₃ : θ ≤ -(L^2/M^2) := by
    rw [le_neg_iff_add_nonpos_right]
    apply nonpos_of_mul_nonpos_right _ (div_pos hm (sq_pos_of_pos hl))
    rw [mul_add,show M/L^2 * (L^2/M^2) = 1/M by field_simp]
    linarith only [h₂]
  have h₄ : √3 < L^2/(2*M^2) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith only [hlarge])
  have he : 3/(6*M^2/L^2) = L^2/(2*M^2) := by field_simp; ring
  rw [he]
  rw [show L^2 / M^2 = 2*(L^2/(2*M^2)) by ring] at h₃
  linarith only [h₃,h₄]

theorem horizon_of_label (hg : IsGreen Γ K) (hY : Classical K φ Y (Ico 0 T))
    (hc : ContDiff ℝ ∞ φ) (ha : a ∈ Ioo 0 T) (hm : 0 < M) (hl : 0 < L)
    (hlarge : 2 * √3 * M^2 < L^2) (q : E) (hj : J Y a q ≤ M / L^2)
    (hd : deriv (fun t => J Y t q) a ≤ -(1/M)) : T-a < 6*M^2/L^2 := by
  obtain ⟨H,hH⟩ := hY.labelFlow hc (tidalIdentity hg) q
  have he := (hH.deriv_det ha).deriv
  simp only [aPath_det] at he
  rw [he] at hd
  exact remaining_time hY hc (tidalIdentity hg) (Ioo_subset_Ico_self ha) q
    (by positivity) (horizon_arithmetic hm hl hlarge
      (hY.2 a (Ioo_subset_Ico_self ha) q) hj hd)

lemma wave_initial_norm {i : Fin 3} {δ : ℝ} {l : ℕ}
    (hφ : Datum φ) (hw : Datum (wave φ i δ l))
    (hY : Initial (wave φ i δ l) Y) (hd : 0 < δ) (hl : 0 < l) :
    seminorm (Y.v 0) ≤ seminorm (u₀ φ) + waveC*δ := by
  rw [hY.2]
  refine (seminorm_periodic_le_add (gradient_periodic hw.1.1) (gradient_periodic hφ.1.1)
    (gradient_smooth hw.1.2.1) (gradient_smooth hφ.1.2.1)).trans (add_le_add le_rfl ?_)
  rw [← gradient_difference hφ hw]
  exact (le_add_of_nonneg_left (Real.iSup_nonneg (fun q =>
    norm_nonneg (u₀ (wave φ i δ l - φ) q)))).trans (wave_norm_le φ i hd.le hl)

lemma prefix_displacement (hY : Classical K φ Y (Ico 0 T)) (ha : 0 < a)
    (ht : t ∈ Ico a T) (hB : 0 ≤ B) (hl : 0 ≤ L) (q : E)
    (h₀ : ‖DV Y a q‖ ≤ B)
    (hf : ∀ s ∈ Ico a t, (t-s) * ‖fderiv ℝ (F K (Y.x s)) q‖ ≤
      B * (L + log (t-a) - log (t-s))) :
    ‖A Y t q - A Y a q‖ ≤ B * ((t-a)*(L+2)) := by
  rcases lt_or_eq_of_le ht.1 with hat|hat
  · have hj : ContinuousAt (fun u => A Y u q) t := by
      have h : ContinuousOn (fun u => A Y u q) (Ico 0 T) :=
        hY.1.continuous_A.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ h => ⟨h,mem_univ _⟩)
      exact h.continuousAt (Ico_mem_nhds (ha.trans hat) ht.2)
    have hlim : Tendsto (fun u => ‖A Y u q - A Y a q‖) (𝓝[<] t) (𝓝 ‖A Y t q - A Y a q‖) :=
      (hj.sub continuousAt_const).norm.continuousWithinAt
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hat] with u hu
    have hy : Classical K φ Y (Ico 0 t) := by
      have hs : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht.2.le
      exact ⟨⟨hY.1.1,fun s h =>
        ⟨(hY.1.2.1 _ (hs h)).1,(hY.1.2.1 _ (hs h)).2.1,
         fun p => ((hY.1.2.1 _ (hs h)).2.2 p).mono hs⟩,
        hY.1.2.2.1.mono (prod_mono_left hs), hY.1.2.2.2.1.mono (prod_mono_left hs),
        fun s h p => ⟨(hY.1.2.2.2.2 _ (hs h) p).1, (hY.1.2.2.2.2 _ (hs h) p).2.mono hs⟩⟩,
        fun s h => hY.2 _ (hs h)⟩
    exact deformation_log_bound hy ha (Ioo_subset_Ico_self hu) hB hl q h₀
      (fun s hs => hf s ⟨hs.1,hs.2.trans_lt hu.2⟩)
  · subst t; simp

end ColdSheet.Three.Density
