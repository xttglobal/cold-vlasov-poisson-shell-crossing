/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Limit.Interpolation
import ColdSheet.Three.Limit.Pass

/-! # Compactness of a sequence controlled in position only -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace ColdSheet.Three.Limit
variable {T β B C L : ℝ} {Z : ℕ → Sheet} {φ : Potential}

def Converges (Z : ℕ → Sheet) (X : Sheet) (T : ℝ) : Prop :=
  TendstoUniformlyOn (fun n => uncurry (Z n).x) (uncurry X.x) atTop (Icc 0 T ×ˢ univ) ∧
  TendstoUniformlyOn (fun n => uncurry (Z n).v) (uncurry X.v) atTop (Icc 0 T ×ˢ univ) ∧
  TendstoUniformlyOn (fun n => uncurry (A (Z n))) (uncurry (A X)) atTop (Icc 0 T ×ˢ univ)

theorem Converges.position {X : Sheet} (h : Converges Z X T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (q : E) : Tendsto (fun n => (Z n).x t q) atTop (𝓝 (X.x t q)) :=
  h.1.tendsto_at (x := (t,q)) ⟨ht,mem_univ _⟩

theorem Converges.speed {X : Sheet} (h : Converges Z X T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (q : E) : Tendsto (fun n => (Z n).v t q) atTop (𝓝 (X.v t q)) :=
  h.2.1.tendsto_at (x := (t,q)) ⟨ht,mem_univ _⟩

theorem Converges.gradient {X : Sheet} (h : Converges Z X T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (q : E) : Tendsto (fun n => A (Z n) t q) atTop (𝓝 (A X t q)) :=
  h.2.2.tendsto_at (x := (t,q)) ⟨ht,mem_univ _⟩

theorem compactness {r : ℕ → ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hβ : 0 < β) (hr : ∀ n, 0 < r n) (hs : ∀ n, 2*r n ≤ T)
    (hr0 : Tendsto r atTop (𝓝 0)) (hi : ∀ n, Initial φ (Z n))
    (hreg : ∀ n, Regularity (Z n) (Icc 0 T))
    (hvel : ∀ n, velocityBound (Z n) T L)
    (hA : ∀ n, ∀ t ∈ Icc 0 T, HolderBound (A (Z n) t) β B)
    (hc : ∀ n m, n ≤ m → ∀ t ∈ Icc 0 T, ∀ q, ‖(Z n).x t q - (Z m).x t q‖ ≤ C*r n^2) :
    ∃ X, Initial φ X ∧ Regularity X (Icc 0 T) ∧ velocityBound X T L ∧
      (∀ t ∈ Icc 0 T, HolderBound (A X t) β B) ∧ Converges Z X T := by
  let S := Icc 0 T ×ˢ (univ : Set E)
  have hx0 : Tendsto (fun n => C * (r n)^2) atTop (𝓝 0) := by
    simpa only [sq, mul_zero] using (hr0.mul hr0).const_mul C
  have hv0 : Tendsto (fun n => (2*C + 2*L) * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr0.const_mul (2*C + 2*L)
  have hD0 : Tendsto (fun n => 2*C*r n + 2*B*(r n)^β) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (hr0.const_mul (2*C)).add ((hr0.rpow_const_nhds_zero hβ).const_mul (2*B))
  obtain ⟨x,hx,-⟩ := complete_on (S := S) (f := fun n => uncurry (Z n).x)
    hx0 (fun n m hnm z hz => hc n m hnm z.1 hz.1 z.2)
  obtain ⟨v,hv,-⟩ := complete_on (S := S) (f := fun n => uncurry (Z n).v)
    hv0 (fun n m hnm z hz =>
      velocity (hr n) (hs n) hL (hreg n).1 (hreg m).1
        (fun _ hu _ ht => (hvel n).time hu ht) (fun _ hu _ ht => (hvel m).time hu ht)
        (hc n m hnm) hz.1 z.2)
  obtain ⟨D,hD,-⟩ := complete_on (S := S) (f := fun n => uncurry (A (Z n)))
    hD0 (fun n m hnm z hz => deformation (hr n) hC hB hβ.le
      ((hreg n).2.1 z.1 hz.1) ((hreg m).2.1 z.1 hz.1) (hA n z.1 hz.1) (hA m z.1 hz.1)
      (hc n m hnm z.1 hz.1) z.2)
  let X : Sheet := ⟨curry x,curry v⟩
  have hxp (t : ℝ) (ht : t ∈ Icc 0 T) (q : E) :
      Tendsto (fun n => (Z n).x t q) atTop (𝓝 (X.x t q)) :=
    hx.tendsto_at (x := (t,q)) ⟨ht,mem_univ _⟩
  have hvp (t : ℝ) (ht : t ∈ Icc 0 T) (q : E) :
      Tendsto (fun n => (Z n).v t q) atTop (𝓝 (X.v t q)) :=
    hv.tendsto_at (x := (t,q)) ⟨ht,mem_univ _⟩
  obtain ⟨hk,hl⟩ := pass_kinematic (X := X) (Z := Z) (fun n => (hreg n).1) hL hvel hxp hvp
  obtain ⟨hd,hcont,hh,hdu⟩ := pass_deformation (X := X) (Z := Z)
    (fun n => (hreg n).2.1) (fun n => (hreg n).2.2.1) hA hxp hD
  refine ⟨X,⟨?_,?_⟩,⟨hk,hd,hcont,L,hL,hl⟩,hl,hh,hx,hv,hdu⟩
  · funext q
    exact tendsto_nhds_unique (hxp 0 (left_mem_Icc.mpr hT) q)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => congrFun (hi n).1.symm q))
  · funext q
    exact tendsto_nhds_unique (hvp 0 (left_mem_Icc.mpr hT) q)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => congrFun (hi n).2.symm q))

end ColdSheet.Three.Limit
