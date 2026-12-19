/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Cost
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Every locally integrable control gives a path ending at the given point.
Appending a straight segment transports the endpoint. -/
noncomputable section
open MeasureTheory Set Filter Function
namespace ColdSheet.Three.Weak.SP

abbrev Control := { u : ℝ → Ambient // ∀ a b, IntervalIntegrable u volume a b }

def still : Control := ⟨fun _ => 0,fun _ _ => intervalIntegrable_const⟩

def arc (u : Control) (z : Z) (s : ℝ) : Ambient := z.2 - ∫ r in s..z.1, u.val r

theorem continuous_arc (u : Control) (z : Z) : Continuous (arc u z) := by
  have h : arc u z = fun s => z.2 + ∫ r in z.1..s, u.val r := by
    funext s
    rw [arc,intervalIntegral.integral_symm,sub_neg_eq_add]
  rw [h]
  exact continuous_const.add (intervalIntegral.continuous_primitive u.property _)

def path {T : ℝ} (u : Control) (x : Ambient) : ATPath T :=
  ⟨fun t => arc u (T,x) t, (continuous_arc _ _).comp continuous_subtype_val⟩

lemma read_path {T : ℝ} (hT : 0 < T) (u : Control) (x : Ambient) {t : ℝ}
    (ht : t ∈ Icc 0 T) : read hT (path u x) t = arc u (T,x) t := by
  change arc u (T,x) (clampTime T t) = _
  rw [clamp_eq ht]

lemma driven_path {T : ℝ} (hT : 0 < T) (u : Control) (x : Ambient) :
    Driven hT (path u x) u.val := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp (u.property _ _),?_⟩
  intro t ht
  rw [read_path hT u x ht,read_path hT u x ⟨le_rfl,hT.le⟩,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1]
  simp only [arc]
  rw [← intervalIntegral.integral_add_adjacent_intervals (u.property 0 t) (u.property t T)]
  abel

def shift (u : Control) (d : ℝ) : Control :=
  ⟨fun s => u.val (s+d),fun a b => (IntervalIntegrable.comp_add_right_iff
    (f := u.val) (a := a) (b := b) (c := d)).mpr (u.property _ _)⟩

lemma arc_shift (u : Control) (t d : ℝ) (x : Ambient) (s : ℝ) :
    arc (shift u d) (t,x) s = arc u (t+d,x) (s+d) := by
  simp only [arc,shift,intervalIntegral.integral_comp_add_right]

def append (u : Control) (t : ℝ) (v : Ambient) : Control :=
  ⟨fun s => if s ≤ t then u.val s else v, by
    intro a b
    apply intervalIntegrable_iff.mpr
    have hu := intervalIntegrable_iff.mp (u.property a b)
    have hv := intervalIntegrable_iff.mp
      (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := v))
    exact Integrable.piecewise (s := Iic t) measurableSet_Iic hu.integrableOn hv.integrableOn⟩

lemma tail_integral (u : Control) (v : Ambient) {t s a : ℝ} (ht : t ≤ s) (hs : s ≤ a) :
    (∫ r in s..a, (append u t v).val r) = (a-s) • v := by
  rw [← intervalIntegral.integral_const]
  apply intervalIntegral.integral_congr_Ioo_of_le hs
  intro r hr
  exact if_neg (not_le.mpr (ht.trans_lt hr.1))

lemma arc_append (u : Control) (v x : Ambient) {t d s : ℝ} (hd : 0 ≤ d) (hs : s ≤ t) :
    arc (append u t v) (t+d,x+d • v) s = arc u (t,x) s := by
  have he : (∫ r in s..t, (append u t v).val r) = ∫ r in s..t, u.val r := by
    exact intervalIntegral.integral_congr_Ioo_of_le hs fun r hr => if_pos hr.2.le
  simp only [arc]
  rw [← intervalIntegral.integral_add_adjacent_intervals ((append u t v).property s t)
    ((append u t v).property t (t+d)),he,tail_integral u v le_rfl (le_add_of_nonneg_right hd),
    add_sub_cancel_left,add_sub_add_right_eq_sub]

lemma arc_tail (u : Control) (v x : Ambient) {t d s : ℝ} (hs : s ∈ Icc t (t+d)) :
    arc (append u t v) (t+d,x+d • v) s = x + (s-t) • v := by
  simp only [arc]
  rw [tail_integral u v hs.1 hs.2,add_sub_assoc,← sub_smul]
  congr 2
  ring

end ColdSheet.Three.Weak.SP
