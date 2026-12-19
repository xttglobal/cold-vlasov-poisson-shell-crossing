/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Track.Follow
import ColdSheet.Three.Track.Target

/-! Transverse tracking and a compressed label from the amplitude equation. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace ColdSheet.Three.Density

theorem tracking_of_amplitude {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    (ha : ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 → WaveAmplitude K φ i δ) :
    ∀ φ, Datum φ → ∃ i : Fin 3, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (X : Sheet) (T t₀ : ℝ), Classical K φ X (Ico 0 T) ∧ t₀ < T ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ M : ℝ, 0 < M ∧ ∀ᶠ l : ℕ in atTop,
        ∃ a ∈ Ioc (0 : ℝ) t₀, ∀ S Y, Classical K (wave φ i δ l) Y (Ico 0 S) →
          (∀ s ∈ Ico 0 S, s ≤ a → ∀ q (v : E), v i = 0 →
            ‖A X s q v - A Y s q v‖ ≤ e * ‖v‖) ∧
          (a < S → (∀ s ∈ Icc 0 a, ∀ q, ‖A Y s q‖ ≤ M) ∧
            (∀ q, ‖DV Y a q‖ ≤ M) ∧
            ∃ q, J Y a q ≤ M / (log l)^2) := by
  intro φ hφ
  obtain ⟨i,hi⟩ := ha φ hφ
  refine ⟨i,?_⟩
  intro δ hδ hδ'
  obtain ⟨X,T,U,c,W,D,V,B,hX,hu,hc,hW,hB,hV,hp,hinit,hd,hform,hfirst⟩ := hi δ hδ hδ'
  have hU : 0 < U := by
    obtain ⟨_,a,ha,_⟩ := hfirst.exists
    exact ha.1.trans_le ha.2
  obtain ⟨M,hM,htrack⟩ := Track.follow hg hφ hδ hX hu.2 hU hc hW hB hV hp hinit hd hform
  obtain ⟨C,hC,hLip⟩ := amplitude_bounds (i := i) hu.2 hW (fun s hs => (hp s hs).1)
  obtain ⟨R,hR,hbase⟩ := background_norm hX hu.2
  obtain ⟨P,hP,hdet⟩ := BeforeTime.min_quadratic
  let N := max M (P*M^2*(1+2*R))
  have hMN : M ≤ N := le_max_left _ _
  refine ⟨X,T,U,hX,hu.2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  refine ⟨N,hM.trans_le hMN,?_⟩
  filter_upwards [hfirst,htrack,log_two_scale C he] with l hl ht hs
  obtain ⟨a,ha,⟨p,hp⟩,hgap⟩ := hl
  obtain ⟨hl',hη,he',hfrac,hscale⟩ := hs
  refine ⟨a,ha,?_⟩
  intro S Y hY
  have hf := ht a ha hgap S Y hY
  constructor
  · intro s hs hsa q v hvi
    have hv := (hf s hs hsa q).2.2 v
    rw [hvi,mul_zero,zero_smul,add_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
  intro has
  have hf' := hf a ⟨ha.1.le,has⟩ le_rfl
  refine ⟨fun s hs q => (hf s ⟨hs.1,hs.2.trans_lt has⟩ hs.2 q).1.trans hMN,
    fun q => (hf' q).2.1.trans hMN,?_⟩
  obtain ⟨q,hq,hcos⟩ := phase_label hl' p i
  have hphase : |1-W a q i| ≤ 2 * (1/(log l)^2) := by
    have h := ((hLip a ⟨ha.1.le,ha.2⟩).2 p q).trans
      ((mul_le_mul_of_nonneg_left hq hC.le).trans hscale)
    rw [hp] at h
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,hη],by linarith only [(abs_le.mp h).2]⟩
  have hq' := (hf' q).2.2
  rw [hcos] at hq'
  have hj := compress_wave hR (by positivity : 0 < P*M^2) hη hfrac _ _ _
    (hbase a ⟨ha.1.le,ha.2⟩ q) hphase hq' (hdet M hM _ (hf' q).1)
  refine ⟨q,hj.trans ?_⟩
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end ColdSheet.Three.Density
