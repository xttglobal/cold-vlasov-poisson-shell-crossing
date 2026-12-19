/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.SizeTime
import ColdSheet.Three.Window

/-! # Uniform smallness of the unweighted directional integral
The first margin controls only transversality. The other margins may
depend on the desired error, on the Hölder exponent and on its bound.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Geometry

variable {K : Field} {Γ χ φ : Potential} {X : Sheet} {τ : ℝ}

theorem directional_size (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ β ∈ Ioc (0:ℝ) (1/2), ∀ Q σ : ℝ, 0 ≤ Q → 0 < σ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Window) (Y : Sheet) (t ε : ℝ),
      w.τ = τ → w.η ≤ η₀ → w.C₀*w.h ≤ δ → w.h ≤ δ →
      β+β ≤ w.aMin → w.BStar ≤ Q → ε ∈ Ioo (0:ℝ) δ →
      MapClass X Y w t → ∀ p v,
      ‖linearForce (softened K χ ε) Y (direction Y v) w t (fun _ => 1) p‖ ≤ σ*‖v‖ := by
  obtain ⟨δ₁,H,hδ₁,hH,hcount⟩ := ball_count hτ hc hi
  obtain ⟨δ₂,R,hδ₂,hR,hrec⟩ := recover_uniform hτ hc hi
  obtain ⟨δ₃,hδ₃,hprof⟩ := profile_bound hχ hτ hc hi
  obtain ⟨M,hM,hgrad⟩ := class_gradient hτ hc hi
  obtain ⟨C,hC,hK⟩ := kernel_diff hg.2.1 (softBounds hg hχ) hM
  refine ⟨min δ₁ δ₃,lt_min hδ₁ hδ₃,?_⟩
  intro β hb Q σ hQ hσ
  obtain ⟨D,_,hgrade⟩ := graded_radius_bound hH hb.1 (hb.2.trans (by norm_num))
  obtain ⟨_,_,hgrade'⟩ := graded_radius_bound hH (add_pos hb.1 hb.1) (by linarith only [hb.2])
  obtain ⟨P,_,hp⟩ := hprof β hb.1
  obtain ⟨ρ,hρ,hsmall⟩ := choose_size (tanCost M (C*(1+M)) R Q) Q D R P hb.1 hσ
  obtain ⟨δ₄,hδ₄,hdef⟩ := contact_small hτ hc hi (by positivity : 0 < (ρ^β)^2)
  let δ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min (ρ^4) (1/4))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro w Y t ε hw hη hsm hh hmin hmax hε hy p v
  obtain ⟨⟨⟨h₁,h₂⟩,h₃₄⟩,hrest⟩ := (show ((w.C₀*w.h ≤ δ₁ ∧ w.C₀*w.h ≤ δ₂) ∧
      w.C₀*w.h ≤ min δ₃ δ₄) ∧ w.C₀*w.h ≤ min (ρ^4) (1/4) from by
      simpa only [δ,le_min_iff] using hsm)
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₃₄
  have hδ4 : δ ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := hδ4.trans (by norm_num)
  have hε' : ε ∈ Ioo (0:ℝ) (1/4) :=
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hε1 : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.le.trans hδ1⟩
  have hε4 : ε ≤ δ₄ := hε.2.le.trans ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hlen := hh.trans hδ1
  have hh' : w.h ≤ ρ^4 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcnt := hcount w Y t hw (le_min_iff.mp hη).1 h₁ hlen hy
  obtain ⟨hi₁,hcost⟩ := hgrade w t Y hy.2.1 hcnt ε hε1 p p 1 ⟨one_pos,le_rfl⟩
  have hi₂ := (hgrade' w t Y hy.2.1 hcnt ε hε1 p p 1 ⟨one_pos,le_rfl⟩).1
  have hprofile := hp w Y t hw (le_min_iff.mp hη).2 h₃ hlen hy ε hε' 1 ⟨one_pos,le_rfl⟩ p
  rw [Real.log_one,sub_zero,mul_one] at hcost hprofile
  have hs := graded_short hy hb.1 hρ hh' hε1 p hi₁ hi₂ hcost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall (norm_nonneg v))
  refine dir_integral_cost hg hχ hy hε' hb.1 hmin hmax hρ hh' hM hC hR hQ
    (hgrad w Y t hw (hsm.trans hδ1) hy) (hrec w Y t hw h₂ hy)
    (fun s hs p q he => hdef w Y t hw h₄ hy s hs p q (he.trans hε4)) ?_ p v hi₂ hs hprofile
  intro x r hr hx
  have hk := hK ε hε1 x r hr hx
  exact ⟨hk.1,hk.2.1⟩

theorem crossing_size (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hτ : 0 < τ) (hc : Classical K φ X (Ico 0 τ)) (hi : Inputs X τ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0:ℝ) η₀, ∀ P b H G : ℝ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let w := crossingWindow τ h η P b H G
      ∀ (Y : Sheet) (u : ℝ), MapClass X Y w u → ∀ p v,
      ‖linearForce (softened K χ ε) Y (fun s q => A Y s q v) w u (fun _ => 1) p‖ ≤ η/2 * ‖v‖ := by
  obtain ⟨η₀,hη₀,hs⟩ := directional_size hg hχ hτ hc hi
  refine ⟨η₀,hη₀,?_⟩
  intro η hη P b H G
  obtain ⟨δ,hδ,hest⟩ := hs (1/128) (by constructor <;> norm_num) (max 0 H) (η/2)
    (le_max_left _ _) (half_pos hη.1)
  filter_upwards [crossing_small hτ hδ η P b H G 1,Ioo_mem_nhdsGT hδ] with h hh hδ'
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  intro w Y u hy
  have hh' := hh.2.2.2.1
  exact hest w Y u ε rfl hη.2 (show P*h ≤ δ by linarith only [hh',hδ'.1])
    hδ'.2.le (by change (1:ℝ)/128+1/128 ≤ 1/64; norm_num) (le_max_right _ _) hε hy

end ColdSheet.Three.Geometry
