/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.ClassicalInterval
import ColdSheet.Three.Window.Selection
import ColdSheet.Three.RegularResult
import ColdSheet.Three.Kernel
import ColdSheet.Three.Before
import ColdSheet.Three.Before.Continuation
import ColdSheet.Three.Weak
import ColdSheet.Three.Density
import ColdSheet.Three.Cross.Windows
import ColdSheet.Three.Paired.Localize
import ColdSheet.Three.Paired.Complete
import ColdSheet.Three.Superposition.Complete
import ColdSheet.Three.Maximal.Result

/-! # Cold matter past the first crossing

The statement file defines the goals independently. The four conclusions of A use the same constructed sheet. -/
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace ColdSheet.Three
variable {Γ : Potential} {K : Field}

section
variable (hg : IsGreen Γ K)

include hg in
/-- Parts (i), (ii) and (iv), with an arbitrarily small geometric threshold.
No superposition or singular integral bound for a competing law is used. -/
theorem theoremA_regular (χ : Potential) (hχ : Mollifier χ) (φ : Potential) (hφ : InG K φ) :
    ∃ R, Classical K φ R (Ico 0 (tStar K φ)) ∧ Inputs R (tStar K φ) ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → ∃ (T η c₀ c M D : ℝ) (X : Sheet) (w : Window), tStar K φ < T ∧
      0 < η ∧ 0 < c₀ ∧ 0 < c ∧ 0 < M ∧ 0 < D ∧
      w.τ = tStar K φ ∧ w.η ≤ δ₀ ∧ w.C₀*w.h ≤ δ₀ ∧ 0 < w.h ∧ w.h ≤ 1 ∧
      Extension K φ X T ∧ SheetUnique K φ X T η ∧ MapClass R X w T ∧
      BallCount X (Icc 0 T) D ∧ SoftRate K χ φ X T (1/32) M ∧ LatticeRate K χ φ X T c₀ c M := by
  have hτ := (classicalInterval hg hφ.1).2.1
  obtain ⟨R,hc,hi⟩ := before_crossing hg φ hφ
  exact ⟨R,hc,hi,regularResult hg hχ hφ.1.1 hτ hc hi
    (Bootstrap.selection hg hχ hτ hc hi
      (Geometry.shift_windows hg hχ hτ hc hi
        (Geometry.localize hχ hτ hc hi (Geometry.paired_local hχ hτ hc hi))))⟩

include hg in
theorem theoremA : TheoremA K := by
  intro χ hχ φ hφ
  have hτ := (classicalInterval hg hφ.1).2.1
  obtain ⟨R,hc,hi,hreg⟩ := theoremA_regular hg χ hχ φ hφ
  obtain ⟨δ,hδ,hweak⟩ := Weak.window_estimate hg hφ hτ hc hi
  obtain ⟨T,η,c₀,c,M,D,X,w,hT,hη,hc₀,hc',hM,hD,hw,he,hp,hh,hh1,hX,huni,hm,hcount,
    hsoft,hlat⟩ := hreg δ hδ
  have hs := hweak w X T D hw he hp hh hh1 hm hX hT hD hcount
  exact ⟨T,η,1/32,c₀,c,M,X,hT,hη,by norm_num,hc₀,hc',hM,hX,huni,
    weakUnique_of_ballCount hg hX (hτ.trans hT) hD.le hcount Weak.euclideanSuperposition hs,
    hsoft,hlat⟩
end

theorem theoremB (hg : IsGreen Γ K) : TheoremB K := Density.densityResult hg

/-- A single mean-zero Green potential and its field satisfy all the conclusions. -/
theorem coldMatter :
    ∃ (Γ : Potential) (K : Field), IsGreen Γ K ∧ FirstCrossing K ∧ TheoremA K ∧ TheoremB K := by
  obtain ⟨Γ,K,hg⟩ := greenExists
  exact ⟨Γ,K,hg,firstCrossing_complete hg,theoremA hg,theoremB hg⟩

end ColdSheet.Three
