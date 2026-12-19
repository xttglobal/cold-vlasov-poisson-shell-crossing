/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SlicePatches
import ColdSheet.Three.Geometry.Size
import ColdSheet.Three.Early.BootstrapVelocity
import ColdSheet.Three.Window.Bounds
import ColdSheet.Three.Early.WindowStart
import ColdSheet.Three.Geometry.Windows

/-! # Choosing the constants in Sections 6 and 7

The geometric smallness threshold is fixed before the competitor's
Hölder exponent and bounds. The constant in the weighted estimate is
chosen afterwards. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ColdSheet.Three.Bootstrap
open Geometry
variable {Γ χ φ : Potential} {K : Field} {R : Sheet} {τ : ℝ}

lemma exponent_bounds {h : ℝ} (hh : 0 < h) (η P b H G : ℝ) :
    let w := crossingWindow τ h η P b H G
    AntitoneOn w.α (w.interval (τ+h/2)) ∧
      ∀ t ∈ w.interval (τ+h/2), w.α t ∈ Icc w.aMin w.aMax := by
  intro w
  have hk : 0 ≤ (64*h)⁻¹ := by positivity
  have hs : w.start = τ-h/2 := rfl
  have hsmall : (64*h)⁻¹ * (τ+h/2-w.start) ≤ (1/32:ℝ)/2 := by
    rw [hs,show τ+h/2-(τ-h/2) = h by ring,inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).mpr (le_of_eq (by ring))
  refine ⟨(Sheet.decline_antitone (1/32) w.start hk).antitoneOn _,?_⟩
  intro t ht
  have h := Sheet.decline_mem hk hsmall (ht.1.trans ht.2) ht.2
  rw [show (1/32:ℝ)/2 = 1/64 by norm_num] at h
  exact h

theorem selection (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < tStar K φ) (hc : Classical K φ R (Ico 0 (tStar K φ))) (hi : Inputs R (tStar K φ))
    -- Hypothesis: §6.3. Signed displacement of distant contacts in the two exponent ranges.
    (hwin : ∀ δ P H G : ℝ, 0 < δ → 0 < P → 0 < H → 0 < G → ∃ η b C : ℝ,
      0 < η ∧ 6*η ≤ δ ∧ 0 < b ∧ 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let w := crossingWindow (tStar K φ) h η P b H G
        let T := tStar K φ + h/2
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ShiftEstimate K χ R w ε C) ∧
        (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C' : ℝ, 0 < C' ∧
          ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
            ShiftEstimate K χ R (Sheet.postWindow w (2*η) β B F a k) ε C')) :
    ∀ δ : ℝ, 0 < δ → ∃ η P b H G C : ℝ, 0 < η ∧ 6*η ≤ δ ∧ 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let w := crossingWindow (tStar K φ) h η P b H G
        let T := tStar K φ + h/2
        (∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ R w ε C) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ Y, SoftSheet K χ ε φ Y T → MapClass R Y w T) ∧
        (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C' : ℝ, 0 < C' ∧
          ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
            LinearEstimate K χ R (Sheet.postWindow w (2*η) β B F a k) ε C') := by
  obtain ⟨κ,hκ,hest⟩ := linearEstimate hg hχ hτ hc hi
  obtain ⟨P,H,hP,hH,hstart⟩ := Early.window_start hg hχ hτ hc hi
  obtain ⟨η₀,hη₀,hsize⟩ := crossing_size hg hχ hτ hc hi
  obtain ⟨ρ,G,hρ,hG,hforce⟩ := Early.crossing_force hg hχ hτ hc hi
    (β := 1/64) (by constructor <;> norm_num) hH
  intro δ hδ
  obtain ⟨η,b,C,hη,hη',hb,hC,hs⟩ :=
    hwin (min δ (min κ (min 1 η₀))) P H G (by positivity) hP hH hG
  obtain ⟨D,hD,hd⟩ := hest (1/64) (by constructor <;> norm_num) H hH.le
  obtain ⟨hηδ,hrest⟩ := le_min_iff.mp hη'
  obtain ⟨hηκ,hηr⟩ := le_min_iff.mp hrest
  obtain ⟨hη₁,hη₂⟩ := le_min_iff.mp hηr
  have hdir := hsize η ⟨hη,by linarith only [hη,hη₂]⟩ P b H G
  have hinit := hstart P H η b G le_rfl le_rfl hη (by linarith only [hη₁]) hb
  refine ⟨η,P,b,H,G,C+D,hη,hηδ,add_nonneg hC hD.le,?_⟩
  filter_upwards [hs,hinit,hdir,crossing_small hτ hκ η P b H G (C+D),
    Ioc_mem_nhdsGT (show 0 < (P/8)/G by positivity),
    Ioc_mem_nhdsGT (div_pos hρ hP)] with h hw hin hdirection hsmall hg' hr
  obtain ⟨h₁,h₃⟩ := hw
  have hρ' : P*h ≤ ρ := by rw [mul_comm]; exact (le_div_iff₀ hP).mp hr.2
  obtain ⟨hh,hh1,h0,hP',hlen,σ,hσ,hσ',hslope⟩ := hsmall
  let w := crossingWindow (tStar K φ) h η P b H G
  let T := tStar K φ+h/2
  have he : Ioo (0:ℝ) (1/4) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hT : 0 < T := by unfold T; positivity
  have hl : T-w.start = h := hlen
  have ht : w.start ≤ T := sub_nonneg.mp (hh.le.trans hl.ge)
  have hF : G*h ≤ P/8 := by rw [mul_comm]; exact (le_div_iff₀ hG).mp hg'.2
  have hlin : ∀ᶠ ε in 𝓝[>] (0:ℝ), LinearEstimate K χ R w ε (C+D) := by
    filter_upwards [h₁,he] with ε hshift hε
    exact hd w ε C rfl (show η ≤ κ by linarith only [hη,hηκ])
      (show P*h ≤ κ by linarith only [hP',hh]) hh1 le_rfl le_rfl hε hshift
  refine ⟨hlin,?_,?_⟩
  · filter_upwards [hlin,hin,hdirection,Ioc_mem_nhdsGT zero_lt_one] with ε he' hin' hdir' hε Y hy
    obtain ⟨hA,hV,hx⟩ := hin' _ hy
    obtain ⟨ha,hi'⟩ := exponent_bounds (τ := tStar K φ) hh η P b H G
    exact window_bound (w := w) hg hχ hε hT hy h0 ht le_rfl ha hi'
      (by change (0:ℝ) < 1/64; norm_num) (by change (1:ℝ)/32 ≤ 1/4; norm_num)
      hh hP hη hG hH hF (add_nonneg hC hD.le) hσ (hl.le.trans hh1) (by rw [hl]; exact hσ')
      hslope hA hV hx he' (fun u hu hm q => ⟨hforce w Y u rfl hρ' le_rfl le_rfl hm u ⟨hu.1,le_rfl⟩ ε hε q,
        Early.dv_of_size hg hχ hε hT hy h0 hu (half_pos hη).le
          (fun p v hv => (hdir' Y u hm p v).trans (by rw [hv,mul_one])) q⟩)
  · intro β hb B F hB hF
    obtain ⟨C',hC',hcomp⟩ := h₃ β hb B F hB hF
    have hb' : β/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos hb.1,by linarith only [hb.2]⟩
    obtain ⟨D',hD',hd'⟩ := hest (β/2) hb' B hB.le
    refine ⟨C'+D',add_pos hC' hD',?_⟩
    intro a ha k hk
    filter_upwards [hcomp a ha k hk,he] with ε hshift hε
    exact hd' (Sheet.postWindow w (2*η) β B F a k) ε C' rfl
      (show 3*(2*η) ≤ κ by linarith only [hηκ]) hP' hh1 le_rfl le_rfl hε hshift

end ColdSheet.Three.Bootstrap
