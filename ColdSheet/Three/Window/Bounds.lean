/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Window.Continue
import ColdSheet.Three.Window.Position
import ColdSheet.Three.Early.Bootstrap

/-! # Closing the softened window from the two force estimates -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ColdSheet.Three.Bootstrap
variable {w : Window} {R Y : Sheet} {K : Field} {Γ χ φ : Potential} {T ε C σ : ℝ}

lemma start_class (hT : 0 < T) (hy : SmoothSheet K φ Y (Icc 0 T))
    (h0 : 0 ≤ w.start) (ht : w.start ≤ T) (hw : T ≤ w.τ+w.h/2)
    (ha : w.α w.start ∈ Icc w.aMin w.aMax) (ha₀ : 0 < w.aMin) (ha₁ : w.aMax < 1/2)
    (hp : 0 < w.C₀*w.h) (hη : 0 < w.η) (hB : 0 < w.BStar)
    (hA : HolderBound (A Y w.start) w.aMax (w.BStar/8))
    (hx : ∀ q, ‖A Y w.start q - A R w.start q‖ ≤ w.cStar*w.h ∧
      ‖Y.x w.start q - R.x w.τ q‖ ≤ w.C₀*w.h/8 ∧
      ‖A Y w.start q - A R w.τ q‖ ≤ w.C₀*w.h/8 ∧
      ‖DV Y w.start q - DV R w.τ q‖ ≤ w.η/4) :
    MapClass R Y w w.start := by
  refine ⟨⟨le_rfl,ht.trans hw⟩,Sheet.regularity_mono (regular hT hy) (Icc_subset_Icc h0 ht),
    ?_,ha₀,ha₁,fun q => (hx q).1,?_⟩
  · intro s hs r hr _
    rw [le_antisymm hs.2 hs.1,le_antisymm hr.2 hr.1]
  intro s hs
  have he := le_antisymm hs.2 hs.1
  subst s
  refine ⟨ha,?_,Eventually.of_forall (fun q => ?_),
    Early.holder_weaken hA hB.le (by linarith) (ha₀.le.trans ha.1) ha.2,?_⟩
  · exact (add_le_add (ciSup_le fun q => (hx q).2.1)
      (ciSup_le fun q => (hx q).2.2.1)).trans (by linarith only [hp])
  · exact (hx q).2.2.2.trans (by linarith only [hη])
  · intro u hu q
    rw [le_antisymm hu.2 hu.1,sub_self,sub_self,norm_zero,abs_zero,mul_zero]

theorem window_bound (hg : IsGreen Γ K) (hχ : Mollifier χ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hT : 0 < T) (hy : SoftSheet K χ ε φ Y T)
    (h0 : 0 ≤ w.start) (ht : w.start ≤ T) (hw : T ≤ w.τ+w.h/2)
    (ha : AntitoneOn w.α (w.interval T))
    (hi : ∀ s ∈ w.interval T, w.α s ∈ Icc w.aMin w.aMax)
    (ha₀ : 0 < w.aMin) (ha₁ : w.aMax ≤ 1/4) (hh : 0 < w.h)
    (hp : 0 < w.C₀) (hη : 0 < w.η) (hF : 0 < w.BF) (hB : 0 < w.BStar)
    (hG : w.BF*w.h ≤ w.C₀/8) (hC : 0 ≤ C) (hσ : 20*C*σ ≤ 1)
    (h1 : T-w.start ≤ 1) (hshort : (T-w.start)^(1/4:ℝ) ≤ σ)
    (hslope : ∀ t ∈ w.interval T, ∀ z ∈ w.interval t, Sheet.cut t w.start z ≤ σ * (w.α z - w.α t))
    (hA : HolderBound (A Y w.start) w.aMax (w.BStar/8))
    (hV : HolderBound (DV Y w.start) w.aMax (w.BStar/8))
    (hx : ∀ q, ‖A Y w.start q - A R w.start q‖ ≤ w.cStar*w.h ∧
      ‖Y.x w.start q - R.x w.τ q‖ ≤ w.C₀*w.h/8 ∧
      ‖A Y w.start q - A R w.τ q‖ ≤ w.C₀*w.h/8 ∧
      ‖DV Y w.start q - DV R w.τ q‖ ≤ w.η/4 ∧
      ‖Y.v w.start q‖ ≤ w.C₀/8 ∧ ‖DV R w.τ q‖ + w.η ≤ w.C₀/4)
    -- Hypothesis: §6. The weighted estimate and the unweighted size estimate.
    (hlin : LinearEstimate K χ R w ε C)
    (hsize : ∀ u ∈ w.interval T, MapClass R Y w u → ∀ q,
      ‖F (softened K χ ε) (Y.x u) q‖ ≤ w.BF/2 ∧
      ‖DV Y u q - DV Y w.start q‖ ≤ w.η/2) :
    MapClass R Y w T := by
  have hb := start_class hT hy h0 ht hw (hi _ (left_mem_Icc.mpr ht)) ha₀
    (ha₁.trans_lt (by norm_num)) (mul_pos hp hh) hη hB hA (R := R)
    (fun q => ⟨(hx q).1,(hx q).2.1,(hx q).2.2.1,(hx q).2.2.2.1⟩)
  refine persist hT hy h0 ht hw ha hi (mul_pos hp hh) hη hF hB hb ?_
  intro u hu hm
  have hd (r) (hr : r ∈ w.interval u) (p : E) :
      ‖DV Y r p - DV R w.τ p‖ ≤ 3/4*w.η := by
    have h := (hsize r ⟨hr.1,hr.2.trans hu.2⟩ (Sheet.mapClass_mono hm hr) p).2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (DV Y w.start p) _).trans
      (by linarith only [h,(hx p).2.2.2.1])
  have hm' := motion hy hm h0 hu.2 hp hh hF hG (fun q => (hx q).2.2.2.2.1)
    (fun q => (hx q).2.2.2.2.2)
    (fun r hr p => (hd r hr p).trans (by linarith only [hη]))
  have hu' : u ∈ w.interval u := right_mem_Icc.mpr hu.1
  refine ⟨fun q => ?_,fun q => ?_,hd u hu',fun q => ?_,?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (Y.x w.start q) _).trans
      (by linarith only [(hm' q).1,(hx q).2.1])
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (A Y w.start q) _).trans
      (by linarith only [(hm' q).2,(hx q).2.2.1])
  · exact (hsize u hu hm q).1.trans (by linarith only [hF])
  · have hle : u-w.start ≤ T-w.start := by linarith only [hu.2]
    rw [show 3/4*w.BStar = 3*w.BStar/4 by ring]
    exact Early.bootstrap_holder hg hχ he h0 hT hu.2 hy hm hB hC ha₁ hσ (hle.trans h1)
      ((Real.rpow_le_rpow (sub_nonneg.mpr hu.1) hle (by norm_num)).trans hshort)
      (fun t ht' => hslope t ⟨ht'.1,ht'.2.trans hu.2⟩) hlin hA hV u hu'

end ColdSheet.Three.Bootstrap
