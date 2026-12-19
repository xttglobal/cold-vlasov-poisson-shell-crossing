/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Superposition.Curve
import ColdSheet.Three.Superposition.Data

/-! Dynamic programming with free initial position. -/
noncomputable section
open MeasureTheory Set Filter Function intervalIntegral
namespace ColdSheet.Three.Weak.SP

instance : Nonempty Control := ⟨still⟩

def bill (L : Cost) (u : Control) (z : Z) (s : ℝ) : ℝ :=
  L (s,arc u z s) (u.val s)

def spent (L : Cost) (u : Control) (z : Z) : ℝ := ∫ s in (0:ℝ)..z.1, bill L u z s

def value (L : Cost) (z : Z) : ℝ := ⨅ u : Control, spent L u z

variable {L : Cost} {a M R t d T : ℝ} {z : Z}

lemma bill_int (hL : Nice L) (u : Control) (z : Z) {s t : ℝ} (hst : s ≤ t) :
    IntervalIntegrable (bill L u z) volume s t := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp (u.property s t)
  exact hL.integrable hi (continuous_id.prodMk (continuous_arc u z)).measurable

lemma bill_lower (hL : Nice L) (h : Bounds L a M R) (u : Control) (z : Z)
    {s t : ℝ} (hst : s ≤ t) :
    a * (∫ r in s..t, ‖u.val r‖) - (t-s)*M ≤ ∫ r in s..t, bill L u z r := by
  have hint := ((u.property s t).norm.const_mul a)
  have hl := integral_mono_on hst (hint.sub (intervalIntegrable_const (c := M)))
    (bill_int hL u z hst) (fun r _ => (h.2.2.2.1 (r,arc u z r) (u.val r)).1)
  rwa [intervalIntegral.integral_sub hint intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hl

lemma bill_floor (hL : Nice L) (h : Bounds L a M R) (u : Control) (z : Z)
    {s t : ℝ} (hst : s ≤ t) :
    -((t-s)*M) ≤ ∫ r in s..t, bill L u z r := by
  have hh : 0 ≤ a * (∫ r in s..t, ‖u.val r‖) :=
    mul_nonneg h.1 (intervalIntegral.integral_nonneg hst fun _ _ => norm_nonneg _)
  exact (by linarith only [hh,bill_lower hL h u z hst])

lemma value_le (hL : Nice L) (hz : 0 ≤ z.1) (u : Control) :
    value L z ≤ spent L u z := by
  obtain ⟨a,M,R,h⟩ := hL.bounds
  exact ciInf_le ⟨-((z.1-0)*M),forall_mem_range.mpr (fun v => bill_floor hL h v z hz)⟩ u

lemma value_zero (L : Cost) (x : Ambient) : value L (0,x) = 0 := by
  simp [value,spent]

lemma value_end (hT : 0 < T) {c : ℝ}
    (h : ∀ γ u, Driven hT γ u → c ≤ Action hT L γ u) (x : Ambient) : c ≤ value L (T,x) := by
  apply le_ciInf
  intro u
  refine (h _ _ (driven_path hT u x)).trans_eq ?_
  rw [Action,spent,intervalIntegral.integral_of_le hT.le,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [read_path hT u x hs]; rfl

lemma progress (hL : Nice L) (ht : 0 ≤ t) (hd : 0 ≤ d) (x v : Ambient) {C : ℝ}
    (hC : ∀ s ∈ Icc t (t+d), L (s,x+(s-t) • v) v ≤ C) :
    value L (t+d,x+d • v) ≤ value L (t,x) + d*C := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro u
  rw [sub_le_iff_le_add]
  let w := append u t v
  let y : Z := (t+d,x+d • v)
  have htd := le_add_of_nonneg_right (a := t) hd
  refine (value_le (z := y) hL (add_nonneg ht hd) w).trans ?_
  change (∫ s in (0:ℝ)..t+d, bill L w y s) ≤ _
  rw [← integral_add_adjacent_intervals (bill_int hL w y ht) (bill_int hL w y htd)]
  have hleft : (∫ s in (0:ℝ)..t, bill L w y s) = spent L u (t,x) := by
    apply integral_congr_Ioo_of_le ht
    intro s hs
    have he : w.val s = u.val s := if_pos hs.2.le
    simp only [bill,y,he,show arc w (t+d,x+d • v) s = arc u (t,x) s from
      arc_append u v x hd hs.2.le]
  rw [hleft]
  apply add_le_add le_rfl
  refine (intervalIntegral.integral_mono_on_of_le_Ioo htd (bill_int hL w y htd)
    (intervalIntegrable_const (c := C)) ?_).trans_eq ?_
  · intro s hs
    have he : w.val s = v := if_neg (not_le.mpr hs.1)
    have hi : s ∈ Icc t (t+d) := ⟨hs.1.le,hs.2.le⟩
    unfold bill
    rw [he,show arc w y s = x+(s-t) • v from arc_tail u v x hi]
    exact hC s hi
  · rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left]

end ColdSheet.Three.Weak.SP
