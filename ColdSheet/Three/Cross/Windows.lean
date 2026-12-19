/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Cross.Assemble
import ColdSheet.Three.Window
import ColdSheet.Three.Sheet.PostWindow

noncomputable section
open Set Filter Topology
namespace ColdSheet.Three.Geometry

theorem shift_windows {Γ χ φ : Potential} {K : Field} {X : Sheet} {τ : ℝ}
    (hg : IsGreen Γ K) (hχ : Mollifier χ) (hτ : 0 < τ)
    (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) (hp : PairedEstimate K χ X τ) :
    ∀ δ P H G : ℝ, 0 < δ → 0 < P → 0 < H → 0 < G → ∃ η b C : ℝ,
      0 < η ∧ 6*η ≤ δ ∧ 0 < b ∧ 0 ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        let w := crossingWindow τ h η P b H G
        let T := τ + h/2
        (∀ᶠ ε in 𝓝[>] (0:ℝ), ShiftEstimate K χ X w ε C) ∧
        (∀ β ∈ Ioc (0:ℝ) (1/4), ∀ B F : ℝ, 0 < B → 0 < F → ∃ C' : ℝ, 0 < C' ∧
          ∀ a ∈ Ico w.τ T, ∀ k : ℝ, 0 < k → ∀ᶠ ε in 𝓝[>] (0:ℝ),
            ShiftEstimate K χ X (Sheet.postWindow w (2*η) β B F a k) ε C') := by
  obtain ⟨κ,hκ,h⟩ := shift_all hg hχ hτ hc hi hp
  intro δ P H G hδ _ hH _
  let η := min δ κ / 6
  have hη : 0 < η := div_pos (lt_min hδ hκ) (by norm_num)
  have hm : 6*η ≤ min δ κ := by dsimp [η]; linarith
  obtain ⟨hd,hk⟩ := le_min_iff.mp hm
  obtain ⟨C,hC,hest⟩ := h (1/64) H (by norm_num) hH
  refine ⟨η,κ,C,hη,hd,hκ,hC.le,?_⟩
  filter_upwards [crossing_small hτ hκ η P κ H G C] with r hr
  obtain ⟨hr0,hr1,hs,hp',_⟩ := hr
  let w := crossingWindow τ r η P κ H G
  have he : Ioo (0:ℝ) (1/4) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  constructor
  · filter_upwards [he] with ε hε
    exact hest w ε rfl hs le_rfl (show η ≤ κ by linarith only [hη,hk])
      (show P*r ≤ κ by linarith only [hr0,hp']) hr0 hr1 le_rfl
      (show (1:ℝ)/32 ≤ 1/4 by norm_num) le_rfl hε
  · intro β hb B F hB _
    obtain ⟨C',hC',hpost⟩ := h (β/2) B (half_pos hb.1) hB
    refine ⟨C',hC',?_⟩
    intro a _ k _
    filter_upwards [he] with ε hε
    exact hpost (Sheet.postWindow w (2*η) β B F a k) ε rfl hs le_rfl
      (show 3*(2*η) ≤ κ by linarith only [hk]) hp' hr0 hr1 le_rfl hb.2 le_rfl hε

end ColdSheet.Three.Geometry
