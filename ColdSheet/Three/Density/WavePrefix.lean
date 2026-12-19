/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Material
import ColdSheet.Three.Density.WaveEndpoint
import ColdSheet.Three.Density.WaveHolder

/-! # Closing the terminal wave interval from its initial data

The initial derivative costs one power of the frequency. The material
commutator and bounded clock retain a fixed polynomial cost everywhere
on the bootstrap interval. No Sobolev estimates of later densities enter.
-/
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace ColdSheet.Three.Density

variable {Γ φ : Potential} {K : Field} {Y : Sheet} {M C L U a t T κ α B e : ℝ}

lemma classical_prefix (hY : Classical K φ Y (Ico 0 T)) (ht : t ≤ T) :
    Classical K φ Y (Ico 0 t) := by
  have hs : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht
  exact ⟨⟨hY.1.1,fun s h =>
    ⟨(hY.1.2.1 _ (hs h)).1,(hY.1.2.1 _ (hs h)).2.1,
     fun p => ((hY.1.2.1 _ (hs h)).2.2 p).mono hs⟩,
    hY.1.2.2.1.mono (prod_mono_left hs), hY.1.2.2.2.1.mono (prod_mono_left hs),
    fun s h p => ⟨(hY.1.2.2.2.2 _ (hs h) p).1, (hY.1.2.2.2.2 _ (hs h) p).2.mono hs⟩⟩,
    fun s h => hY.2 _ (hs h)⟩

lemma initial_log (hU : 0 < U) (hC : 0 < C) :
    ∀ᶠ l : ℕ in atTop, 1 ≤ log l ∧ 2*U*(C*l) ≤ exp (2*log l) := by
  have hg : Tendsto (fun l : ℕ => log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*U*C))] with l hl hm
  have hp : 0 < (l:ℝ) := (by positivity : 0 < 2*U*C).trans_le hm
  rw [two_mul (log (l:ℝ)),exp_add,exp_log hp]
  exact ⟨hl,(show 2*U*(C*l) = (2*U*C)*l by ring).le.trans (mul_le_mul_of_nonneg_right hm hp.le)⟩

theorem wave_tail (hg : IsGreen Γ K) (hφ : Datum φ) (i : Fin 3) {δ : ℝ} (hδ : 0 < δ)
    (hU : 0 < U) (hm : 0 < M) (hk : 0 < κ) (he : 0 < e) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ l : ℕ in atTop, ∀ {Y : Sheet} {a T : ℝ},
      Classical K (wave φ i δ l) Y (Ico 0 T) → 0 < a → T ≤ U → T-a ≤ D/(log l)^2 →
      (∀ q, ‖DV Y a q‖ ≤ M) →
      (∀ t ∈ Ico a T, (∀ s ∈ Icc a t, ∀ q, ‖A Y s q - A Y a q‖ ≤ e) →
        ∀ s ∈ Ico 0 t, ∀ q, ‖A Y s q‖ ≤ M+e ∧ κ*(t-s) ≤ J Y s q) →
      ∀ t ∈ Ico a T, ∀ q, ‖A Y t q - A Y a q‖ < e := by
  have hα : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hme := add_pos hm he
  obtain ⟨C,hC,hv⟩ := initial_wave_holder hφ i hδ
  obtain ⟨k,hk',hf⟩ := material_weight hg hme hk hα
  obtain ⟨B,hB,hw⟩ := weighted_bound hU hα hk'
  obtain ⟨P,hP,htail⟩ := terminal_force hg hme hk hα
    (one_le_mul_of_one_le_of_one_le hB one_le_two)
  filter_upwards [initial_log hU hC,small_log_tail (hme.trans_le hP)
    hD he κ, eventually_datum hφ i δ,eventually_gt_atTop (0:ℕ)]
    with l hl htail' hdat hl'
  intro Y a T hY ha hT htime h₀ hdet
  have hvel : HolderBound (DV Y 0) (1/2) (C*l) := by
    rw [DV,hY.1.1.2]; exact hv l hl' hdat _ hα.2.le
  apply deformation_bootstrap hY ha.le he
  intro t ht hnear q
  rcases lt_or_eq_of_le ht.1 with hat | hat
  · have hbound := hdet t ht hnear
    have hy := classical_prefix hY ht.2.le
    have ht' := ht.2.le.trans hT
    have hlog : 1 ≤ 2*log l := one_le_mul_of_one_le_of_one_le one_le_two hl.1
    have hD := mul_nonneg hC.le (Nat.cast_nonneg l)
    have hini := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' zero_le_two) hD).trans hl.2
    have hhold := hw hy.1 ht' hD hlog hini hvel (hf hy hbound)
    simp only [← mul_assoc] at hhold
    exact (htail hY ha ht hl.1 (fun p => (h₀ p).trans (le_add_of_nonneg_right he.le))
      hbound hhold q).trans_lt (htail' _ (sub_pos.mpr hat) ((sub_le_sub_right ht.2.le a).trans htime))
  · subst t
    simpa only [sub_self,norm_zero] using he

end ColdSheet.Three.Density
