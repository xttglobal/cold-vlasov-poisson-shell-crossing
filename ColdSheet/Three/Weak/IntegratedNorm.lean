/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.PrimitiveNorm

/-! # Minkowski without an a priori norm bound, by truncation -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace ColdSheet.Three.Weak

theorem integrated_norm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν]
    {p q : ℝ} {f : β → α → ℝ≥0∞} {u : α → ℝ≥0∞}
    (hp : p.HolderConjugate q) (hf : Measurable (uncurry f))
    (hle : ∀ᵐ x ∂μ, u x ≤ ∫⁻ t, f t x ∂ν) :
    eLpNorm' u p μ ≤ ∫⁻ t, eLpNorm' (f t) p μ ∂ν := by
  let v := fun x => ∫⁻ t, f t x ∂ν
  have hm : Measurable v := hf.lintegral_prod_left'
  let w := fun (n : ℕ) (x : α) => min (v x) (n:ℝ≥0∞)
  have hw (n : ℕ) : Measurable (w n) := hm.min measurable_const
  have hn (n : ℕ) : eLpNorm' (w n) p μ ≤ ∫⁻ t, eLpNorm' (f t) p μ ∂ν := by
    have htop : eLpNorm' (w n) p μ ≤ eLpNorm' (fun _ : α => (n:ℝ≥0∞)) p μ :=
      eLpNorm'_mono_enorm_ae hp.nonneg (Eventually.of_forall fun _ => min_le_right _ _)
    rw [eLpNorm'_const_of_isProbabilityMeasure _ hp.pos,enorm_eq_self] at htop
    exact primitive_norm hp hf (hw n) (ne_top_of_le_ne_top (by finiteness) htop)
      (fun _ => min_le_left _ _)
  have hpow {m : ℝ} (hm : 0 < m) (g : ℕ → ℝ≥0∞) : (⨆ n, g n)^m = ⨆ n, (g n)^m :=
    ((ENNReal.strictMono_rpow_of_pos hm).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hm.ne.symm).2).map_iSup g
  have he (x : α) : (v x)^p = ⨆ n, (w n x)^p := by
    have h : v x = ⨆ n, w n x := by
      change v x = ⨆ n : ℕ, v x ⊓ (n:ℝ≥0∞)
      rw [← inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
    exact (congrArg (fun z : ℝ≥0∞ => z^p) h).trans (hpow hp.pos _)
  have hmono : Monotone (fun n x => (w n x)^p) := fun _ _ h _ =>
    ENNReal.rpow_le_rpow (min_le_min le_rfl (Nat.cast_le.mpr h)) hp.nonneg
  refine (eLpNorm'_mono_enorm_ae (f := u) (g := v) hp.nonneg hle).trans ?_
  change (∫⁻ x, (v x)^p ∂μ)^(1/p) ≤ _
  simp_rw [he]
  rw [lintegral_iSup (fun n => (hw n).pow_const _) hmono,hpow hp.one_div_pos]
  exact iSup_le hn

end ColdSheet.Three.Weak
