/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Distance

/-! # Smoothing a Hölder coefficient at a variable scale

Taking the infimum of Hölder cones, with the radius enlarged by h(x),
gives a pointwise error of order h(x)^α and a local Lipschitz bound of
order h(x)^(α-1). This avoids differentiating a nearest periodic lift.
-/
noncomputable section
open Set Filter
namespace ColdSheet.Three.Geometry

variable {g h : Potential} {a B M ε : ℝ}

def cone (g h : Potential) (B a : ℝ) (x : E) :=
  ⨅ y : E, g y + B * (td x y + h x) ^ a

lemma cone_minorant (hB : 0 ≤ B) (ha : 0 < a) (hg : HolderBound g a B)
    (hh : ∀ x, 0 < h x) (x y) : g x ≤ g y + B * (td x y + h x)^a := by
  have hh' := hg x y
  rw [Real.norm_eq_abs] at hh'
  rw [add_comm, ← sub_le_iff_le_add]
  exact ((le_abs_self _).trans hh').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (td_nonneg _ _) (le_add_of_nonneg_right (hh x).le) ha.le) hB)

lemma cone_le (hB : 0 ≤ B) (ha : 0 < a) (hg : HolderBound g a B)
    (hh : ∀ x, 0 < h x) (x y) : cone g h B a x ≤ g y + B * (td x y + h x)^a :=
  ciInf_le ⟨g x,forall_mem_range.mpr (cone_minorant hB ha hg hh x)⟩ y

lemma cone_error (hB : 0 ≤ B) (ha : 0 < a) (hg : HolderBound g a B)
    (hh : ∀ x, 0 < h x) (x) : |g x - cone g h B a x| ≤ B * h x ^ a := by
  have hle : g x ≤ cone g h B a x := le_ciInf (cone_minorant hB ha hg hh x)
  have h₁ := cone_le hB ha hg hh x x
  rw [(td_zero_iff x x).mpr rfl,zero_add] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [h₁]

lemma cone_periodic (g : Potential) (B a : ℝ) (hh : Periodic3 h) :
    Periodic3 (cone g h B a) := by
  intro x y he
  unfold cone td
  rw [he,hh _ _ he]

lemma power_increment {x y d : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hx : 0 < x) (hy : 0 ≤ y) (hd : 0 ≤ d) (he : y ≤ x+d) :
    y^a ≤ x^a + x^(a-1)*d := by
  have hxd := add_pos_of_pos_of_nonneg hx hd
  refine (Real.rpow_le_rpow hy he ha.le).trans ?_
  have hh := Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right hd) (sub_nonpos.mpr ha1)
  rw [Real.rpow_sub_one hxd.ne', Real.rpow_sub_one hx.ne'] at hh
  refine ((div_le_iff₀ hxd).mp hh).trans_eq ?_
  rw [mul_add,div_mul_cancel₀ _ hx.ne',Real.rpow_sub_one hx.ne']

lemma cone_upper (hB : 0 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1) (hg : HolderBound g a B)
    (hh : ∀ x, 0 < h x) (hM : 0 ≤ M) (hl : ∀ x y, |h x - h y| ≤ M * ‖x-y‖) (x y) :
    cone g h B a x - cone g h B a y ≤ B * (1+M) * h y ^ (a-1) * ‖x-y‖ := by
  rw [sub_le_comm]
  apply le_ciInf
  intro z
  let d := (1+M)*‖x-y‖
  have hd : 0 ≤ d := by unfold d; positivity
  have he : td x z + h x ≤ td y z + h y + d := by
    unfold d
    linarith only [td_triangle x y z,td_le_norm_sub x y,(abs_le.mp (hl x y)).2]
  have hp := power_increment ha ha1 (add_pos_of_nonneg_of_pos (td_nonneg y z) (hh y))
    (add_nonneg (td_nonneg x z) (hh x).le) hd he
  have hpow := Real.rpow_le_rpow_of_nonpos (hh y)
    (le_add_of_nonneg_left (td_nonneg y z)) (sub_nonpos.mpr ha1)
  have hb := hp.trans (add_le_add_right (mul_le_mul_of_nonneg_right hpow hd) _)
  refine sub_le_iff_le_add.mpr ((cone_le hB ha hg hh x z).trans ?_)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hb hB) _).trans_eq ?_
  unfold d
  ring

lemma cone_continuous (hB : 0 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1) (hg : HolderBound g a B)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hM : 0 ≤ M)
    (hl : ∀ x y, |h x - h y| ≤ M * ‖x-y‖) : Continuous (cone g h B a) := by
  let C := B*(1+M)*ε^(a-1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (x y) : cone g h B a x - cone g h B a y ≤ C*‖x-y‖ :=
    (cone_upper hB ha ha1 hg (fun z => hε.trans_le (hh z)) hM hl x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε (hh y) (sub_nonpos.mpr ha1)) (by positivity))
          (norm_nonneg _))
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C,hC⟩) (f := cone g h B a) ?_).continuous
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have hba := hb y x
  rw [norm_sub_rev] at hba
  exact abs_sub_le_iff.mpr ⟨hb _ _,hba⟩

lemma cone_small_step (hB : 0 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1) (hg : HolderBound g a B)
    (hε : 0 < ε) (hh : ∀ x, ε ≤ h x) (hM : 0 ≤ M)
    (hl : ∀ x y, |h x - h y| ≤ M * ‖x-y‖) {x y} (hd : M * ‖x-y‖ ≤ ε/2) :
    |cone g h B a x - cone g h B a y| ≤ 2 * B * (1+M) * h y ^ (a-1) * ‖x-y‖ := by
  have hp (z) := hε.trans_le (hh z)
  have hb := cone_upper hB ha ha1 hg hp hM hl
  have hxy : h y / 2 ≤ h x := by linarith only [(abs_le.mp (hl x y)).1,hd,hh y]
  have hpow : h x ^ (a-1) ≤ 2 * h y ^ (a-1) := by
    refine (Real.rpow_le_rpow_of_nonpos (half_pos (hp y)) hxy (sub_nonpos.mpr ha1)).trans ?_
    rw [Real.rpow_sub_one (half_pos (hp y)).ne',Real.rpow_sub_one (hp y).ne']
    have hh' := Real.rpow_le_rpow (half_pos (hp y)).le (half_le_self (hp y).le) ha.le
    refine (div_le_div_of_nonneg_right hh' (half_pos (hp y)).le).trans_eq ?_
    ring
  rw [abs_sub_le_iff]
  constructor
  · have hh' := hp y
    have hpos : 0 ≤ B*(1+M)*h y^(a-1)*‖x-y‖ := by positivity
    exact (hb _ _).trans (by linarith only [hpos])
  · have h' := hb y x
    rw [norm_sub_rev] at h'
    exact h'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ B*(1+M) by positivity)) (norm_nonneg _)).trans_eq (by ring))

end ColdSheet.Three.Geometry
