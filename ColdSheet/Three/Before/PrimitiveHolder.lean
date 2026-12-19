/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Before.Primitive
import ColdSheet.Three.Interfaces

/-! # Hölder convergence from integrable Hölder bounds in time -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ColdSheet.Three.BeforeTime
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {T t a b β C : ℝ} {w : ℝ → ℝ} {g : ℝ → E → G} {u : E → G}

lemma time_nonneg (hi : ∀ s ∈ Ico 0 T, 0 ≤ w s) :
    0 ≤ ∫ s in Ico 0 T, w s :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ico).mono hi)

lemma time_mono (hi : IntegrableOn w (Ico 0 T)) (hw : ∀ s ∈ Ico 0 T, 0 ≤ w s)
    (ht : t ≤ T) : (∫ s in Ico 0 t, w s) ≤ ∫ s in Ico 0 T, w s :=
  setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ico).mono hw)
    (Eventually.of_forall (Ico_subset_Ico_right ht))

lemma primitive_bound (h0 : ∀ q, ‖u q‖ ≤ C) (hi : IntegrableOn w (Ico 0 T))
    (hw : ∀ s ∈ Ico 0 T, ∀ q, ‖g s q‖ ≤ w s)
    (ht : t ≤ T) (q : E) :
    ‖primitive u g t q‖ ≤ C + ∫ s in Ico 0 T, w s := by
  have hs : Ico 0 t ⊆ Ico 0 T := Ico_subset_Ico_right ht
  refine (norm_add_le _ _).trans (add_le_add (h0 q) ?_)
  refine (norm_integral_le_of_norm_le (hi.mono_set hs)
    ((ae_restrict_mem measurableSet_Ico).mono fun s h => hw s (hs h) q)).trans ?_
  exact time_mono hi (fun s h => (norm_nonneg _).trans (hw s h q)) ht

lemma integrate_holder (hg : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn w (Ico 0 T)) (hw : ∀ s ∈ Ico 0 T, ∀ q, ‖g s q‖ ≤ w s)
    (hh : ∀ s ∈ Ico 0 T, HolderBound (g s) β (w s)) (hab : Ico a b ⊆ Ico 0 T) :
    HolderBound (fun q => ∫ s in Ico a b, g s q) β (∫ s in Ico a b, w s) := by
  intro p q
  have h₁ (r : E) : IntegrableOn (fun s => g s r) (Ico a b) :=
    (idem_integrable hg hi hw r).mono_set hab
  dsimp only
  rw [← integral_sub (h₁ p) (h₁ q),← integral_mul_const]
  exact norm_integral_le_of_norm_le ((hi.mono_set hab).mul_const _)
    ((ae_restrict_mem measurableSet_Ico).mono fun s h => hh s (hab h) p q)

lemma primitive_holder (h0 : HolderBound u β C)
    (hg : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn w (Ico 0 T)) (hw : ∀ s ∈ Ico 0 T, ∀ q, ‖g s q‖ ≤ w s)
    (hh : ∀ s ∈ Ico 0 T, HolderBound (g s) β (w s)) (ht : t ≤ T) :
    HolderBound (primitive u g t) β (C + ∫ s in Ico 0 T, w s) := by
  intro p q
  rw [primitive,primitive,add_sub_add_comm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h0 p q) ?_)
  refine (integrate_holder hg hi hw hh (Ico_subset_Ico_right ht) p q).trans ?_
  exact mul_le_mul_of_nonneg_right (time_mono hi (fun s h => (norm_nonneg _).trans (hw s h p)) ht)
    (Real.rpow_nonneg (td_nonneg _ _) _)

theorem primitive_limit {g : ℝ → E → Mat} {u : E → Mat} (hT : 0 < T)
    (hg : ContinuousOn (Function.uncurry g) (Ico 0 T ×ˢ univ))
    (hi : IntegrableOn w (Ico 0 T)) (hw : ∀ s ∈ Ico 0 T, ∀ q, ‖g s q‖ ≤ w s)
    (hh : ∀ s ∈ Ico 0 T, HolderBound (g s) β (w s)) :
    HolderLimit (primitive u g) T β := by
  intro δ hδ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),self_mem_nhdsWithin,
    (tail_tendsto hT hi).eventually (gt_mem_nhds hδ)] with t ht ht' he
  have ht₀ : 0 ≤ t := (show 0 < t from ht).le
  have ht₁ : t ≤ T := (show t < T from ht').le
  have hs : Ico t T ⊆ Ico 0 T := Ico_subset_Ico_left ht₀
  have hdiff (q : E) : primitive u g T q - primitive u g t q = ∫ s in Ico t T, g s q := by
    rw [primitive,primitive,add_sub_add_left_eq_sub]
    exact tail ⟨ht₀,ht₁⟩ (idem_integrable hg hi hw q)
  have hδ' : (∫ s in Ico t T, w s) ≤ δ := le_of_lt he
  constructor
  · intro q
    rw [norm_sub_rev,hdiff]
    exact (norm_integral_le_of_norm_le (hi.mono_set hs)
      ((ae_restrict_mem measurableSet_Ico).mono fun s h => hw s (hs h) q)).trans hδ'
  · intro p q
    rw [Pi.sub_apply,Pi.sub_apply,← neg_sub (primitive u g T p),← neg_sub (primitive u g T q),
      hdiff,hdiff,neg_sub_neg,norm_sub_rev]
    exact (integrate_holder hg hi hw hh hs p q).trans
      (mul_le_mul_of_nonneg_right hδ' (Real.rpow_nonneg (td_nonneg p q) _))

end ColdSheet.Three.BeforeTime
