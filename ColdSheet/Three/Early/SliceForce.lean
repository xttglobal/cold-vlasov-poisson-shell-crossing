/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Early.SliceChart
import ColdSheet.Three.Early.SliceAverage
import ColdSheet.Three.Geometry.Erase

/-! # Pointwise force from transverse charts

There is no Jacobian or time derivative in this estimate. On each
coordinate slice the centre can depend on the observation point.
-/
noncomputable section
open Set MeasureTheory Filter
namespace ColdSheet.Three.Early
open Geometry

variable {Γ χ : Potential} {K : Field} {β Q L k : ℝ}

theorem force_of_charts (hg : IsGreen Γ K) (hχ : Mollifier χ)
    (hk : k ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hQ : 0 < Q) (hβ : 0 < β) (n : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ Y : Field,
      Lift Y → Differentiable ℝ Y → HolderBound (fderiv ℝ Y) β Q →
      ∀ (W : Fin n → Potential) (i : Fin n → Fin 3),
      (∀ u, ∑ j, W j u = 1) →
      (∀ j, Periodic3 (W j) ∧ Continuous (W j) ∧ HolderBound (W j) β L ∧ ∀ u, ‖W j u‖ ≤ L) →
      (∀ (j : Fin n) (x p : E), ∃ c : E, let P := eraseCoord (i j)
        let y := p + P c
        ∀ z, W j (y+P z) ≠ 0 ∨ W j (y-P z) ≠ 0 →
          k*(td x (Y y) + td (P z) 0) ≤ td x (Y (y+P z)) ∧
          k*(td x (Y y) + td (P z) 0) ≤ td x (Y (y-P z))) →
      ∀ q, ‖F (softened K χ ε) Y q‖ ≤ G := by
  obtain ⟨C,hC,h⟩ := slice_chart hg hχ hk hL hQ hβ
  refine ⟨n*C+1,by positivity,fun ε he Y hl hy hA W i hpart hw hchart q => ?_⟩
  let f := fun j u => W j u • softened K χ ε (Y q-Y u)
  have hc (j) : Continuous (f j) := (hw j).2.1.smul
    (((softBounds hg hχ).1 ε he.1).continuous.comp (continuous_const.sub hy.continuous))
  have hp (j) : Periodic3 (f j) := by
    intro u v huv
    exact congrArg₂ (· • ·) ((hw j).1 u v huv) (softened_periodic hg.2.1 χ ε _ _
      (show proj (Y q-Y u) = proj (Y q-Y v) by rw [proj_sub,proj_sub,hl.proj_eq huv]))
  have hb (j) : ‖∫ u, f j u ∂dq‖ ≤ C := by
    let P := eraseCoord (i j)
    have hP (x y) (hxy : proj x = proj y) : proj (P x) = proj (P y) := eraseCoord_proj _ hxy
    apply slice_average (hc j) (hp j) P hP
    intro p
    obtain ⟨c,hc'⟩ := hchart j (Y q) p
    obtain ⟨hp',hw',hW,hb'⟩ := hw j
    exact ⟨c,h ε he Y (W j) P hl hy hA hp' hw' hW hb' hP
      (eraseCoord_count (i j)) (Y q) (p+P c) hc'⟩
  have heq : F (softened K χ ε) Y q = ∑ j, ∫ u, f j u ∂dq := by
    rw [← integral_finsetSum _ (fun j _ => integrable_dq_cont (hc j))]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [f,← Finset.sum_smul,hpart,one_smul]
  rw [heq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hb j)).trans ?_)
  simp [Finset.sum_const]

end ColdSheet.Three.Early
