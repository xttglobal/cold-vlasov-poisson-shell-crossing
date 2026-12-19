/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Schur

/-! # A polynomial row loss for a variable radius

Replace the source radius by the first larger exponential scale in
the row integral only. The sharp column bound uses the unrounded
radius. The comparison operator itself has no partition. -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def gridLevel (x : ℝ) (n : ℕ) := max x (exp (-(n:ℝ)))
def levels (L : ℝ) := ⌈12*L⌉₊ + 1

theorem grid_up {x y L : ℝ} (hx : exp (-12*L) ≤ x) (hy : x ≤ y) :
    ∃ n ∈ Finset.range (levels L),
      min y 1 ≤ min (gridLevel x n) 1 ∧ gridLevel x n ≤ exp 1 * y := by
  have hy₀ := (exp_pos _).trans_le (hx.trans hy)
  have hye := le_mul_of_one_le_left hy₀.le (one_le_exp_iff.mpr zero_le_one)
  rcases le_total 1 y with h | h
  · refine ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),?_⟩
    simp only [gridLevel,Nat.cast_zero,neg_zero,exp_zero]
    exact ⟨le_min (le_trans (min_le_right y 1) (le_max_right _ _)) (min_le_right _ _),
      max_le (hy.trans hye) (h.trans hye)⟩
  let n := ⌊-log y⌋₊
  have hn : (n:ℝ) ≤ -log y := Nat.floor_le (neg_nonneg.mpr (log_nonpos hy₀.le h))
  have hl := (le_log_iff_exp_le hy₀).mpr (hx.trans hy)
  have hu : (n:ℝ) ≤ (⌈12*L⌉₊:ℝ) :=
    (by linarith only [hn,hl] : (n:ℝ) ≤ 12*L).trans (Nat.le_ceil _)
  have hn' : -log y < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : y ≤ exp (-(n:ℝ)) := (log_le_iff_le_exp hy₀).mp (by linarith only [hn])
  refine ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hu)),
    min_le_min (he.trans (le_max_right _ _)) le_rfl, max_le (hy.trans hye) ?_⟩
  rw [← exp_log hy₀,← exp_add,exp_le_exp]
  linarith only [hn']

theorem levels_bound {L : ℝ} (hL : 1 ≤ L) : (levels L : ℝ) ≤ 14 * L := by
  have h := Nat.ceil_lt_add_one (by linarith only [hL] : 0 ≤ 12*L)
  rw [levels,Nat.cast_add,Nat.cast_one]
  linarith only [h,hL]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {w : α → ℝ} {P : α → α → ℝ → ℝ≥0∞} {A : ℝ≥0∞} {L : ℝ}

def transfer (w : α → ℝ) (P : α → α → ℝ → ℝ≥0∞) (x y : α) : ℝ≥0∞ :=
  if w x ≤ w y then ENNReal.ofReal (w y)⁻¹ * P x y (w y) else 0

private theorem normalize_row {r : ℝ} (hr : 0 < r) {f : α → ℝ≥0∞}
    (h : (∫⁻ y, f y ∂μ) ≤ A * ENNReal.ofReal r) :
    (∫⁻ y, ENNReal.ofReal r⁻¹ * f y ∂μ) ≤ A := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (inv_pos.mpr hr).le,
    inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one,mul_one]

theorem transfer_column (hw : ∀ x, 0 < w x) (hs : ∀ x y r, P x y r = P y x r)
    (h : ∀ᵐ x ∂μ, ∀ r, w x ≤ r → (∫⁻ y, P x y r ∂μ) ≤ A * ENNReal.ofReal r) :
    ∀ᵐ y ∂μ, (∫⁻ x, transfer w P x y ∂μ) ≤ A := by
  filter_upwards [h] with y hy
  refine le_trans ?_ (normalize_row (hw y) (hy _ le_rfl))
  refine lintegral_mono fun x => ?_
  rw [transfer,hs x y]
  split
  · exact le_rfl
  · exact zero_le

omit [MeasurableSpace α] in
private theorem transfer_majorant (hw : ∀ x, exp (-12*L) ≤ w x)
    (hp : ∀ x y r s, 0 < r → 0 < s → min r 1 ≤ min s 1 → P x y r ≤ P x y s)
    (x y : α) :
    transfer w P x y ≤ ∑ n ∈ Finset.range (levels L),
      ENNReal.ofReal (exp 1) * (ENNReal.ofReal (gridLevel (w x) n)⁻¹ * P x y (gridLevel (w x) n)) := by
  rw [transfer]
  split
  next hy =>
    obtain ⟨n,hn,hr,hb⟩ := grid_up (hw x) hy
    let r := gridLevel (w x) n
    have hr₀ : 0 < r := (exp_pos _).trans_le (le_max_right _ _)
    have h₀ := (exp_pos _).trans_le (hw y)
    have hi : (w y)⁻¹ ≤ exp 1 * r⁻¹ := by
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ h₀ hr₀,one_mul]
      exact hb
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hn)
    rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hi) (hp _ _ _ _ h₀ hr₀ hr)
  next => exact zero_le

theorem transfer_row (hL : 1 ≤ L) (hw : ∀ x, exp (-12*L) ≤ w x)
    (hp : ∀ x y r s, 0 < r → 0 < s → min r 1 ≤ min s 1 → P x y r ≤ P x y s)
    (hm : ∀ x r, Measurable (fun y => P x y r))
    (h : ∀ᵐ x ∂μ, ∀ r, w x ≤ r → (∫⁻ y, P x y r ∂μ) ≤ A * ENNReal.ofReal r) :
    ∀ᵐ x ∂μ, (∫⁻ y, transfer w P x y ∂μ) ≤
      ENNReal.ofReal (14 * exp 1) * A * ENNReal.ofReal L := by
  filter_upwards [h] with x hx
  let Q := fun n y => ENNReal.ofReal (exp 1) *
    (ENNReal.ofReal (gridLevel (w x) n)⁻¹ * P x y (gridLevel (w x) n))
  have hQ (n : ℕ) : Measurable (Q n) :=
    ((hm x (gridLevel (w x) n)).const_mul _).const_mul _
  refine (lintegral_mono (μ := μ) (transfer_majorant hw hp x)).trans ?_
  rw [lintegral_finsetSum _ (f := Q) (fun n _ => hQ n)]
  have hqn (n : ℕ) : (∫⁻ y, Q n y ∂μ) ≤ ENNReal.ofReal (exp 1) * A := by
    unfold Q
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (normalize_row ((exp_pos _).trans_le (le_max_right _ _))
      (hx _ (le_max_left _ _))) _
  refine (Finset.sum_le_sum (fun n _ => hqn n)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (levels_bound hL)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 14),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 14),
    mul_assoc, mul_comm (ENNReal.ofReal L), ← mul_assoc, ← mul_assoc]

end ColdSheet.Three.Weak
