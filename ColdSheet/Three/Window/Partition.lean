/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.Radius
import ColdSheet.Three.Regular

/-! # Periodic Lipschitz partition on transverse coordinate balls -/
noncomputable section
open Set
namespace ColdSheet.Three.Bootstrap
open Geometry

lemma fraction {a b c d m e n : ℝ} (hm : 0 < m) (hc : m ≤ c) (hd : 0 < d)
    (hb : 0 ≤ b) (hb' : b ≤ d) (he : |a-b| ≤ e) (hf : |c-d| ≤ n*e) :
    |a/c-b/d| ≤ (1+n)/m*e := by
  have hc' := hm.trans_le hc
  have h : 0 ≤ b/d := div_nonneg hb hd.le
  have h' : b/d ≤ 1 := (div_le_one hd).mpr hb'
  rw [div_mul_eq_mul_div,le_div_iff₀ hm]
  refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans ?_
  have H : (a/c-b/d)*c = (a-b)+(b/d)*(d-c) := by
    rw [sub_mul,div_mul_cancel₀ _ hc'.ne',mul_sub,div_mul_cancel₀ _ hd.ne']
    ring
  rw [show |a/c-b/d| * c = |(a/c-b/d)*c| by rw [abs_mul,abs_of_pos hc'],H,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_mul,abs_of_nonneg h,abs_sub_comm d c]
  exact (mul_le_of_le_one_left (abs_nonneg _) h').trans hf

lemma td_fix_right (p : E) : Continuous (fun x : E => td x p) :=
  continuousOn_univ.mp (cont_td continuousOn_id (continuousOn_const (c := p)))

lemma finite_cover (r : E → ℝ) (hr : ∀ p, 0 < r p) :
    ∃ (n : ℕ) (p : Fin n → E), ∀ x ∈ cube, ∃ i, td x (p i) < r (p i) := by
  classical
  let U : E → Set E := fun p => {x : E | td x p < r p}
  obtain ⟨s,hs⟩ := isCompact_cube.elim_finite_subcover U
    (fun p => isOpen_lt (td_fix_right p) continuous_const)
    (fun x _ => mem_iUnion.mpr ⟨x,show td x x < r x by rw [td_self]; exact hr x⟩)
  let n := Fintype.card ↥s
  let e : Fin n ≃ ↥s := (Fintype.equivFin ↥s).symm
  let p := fun i => (e i).val
  refine ⟨n,p,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hz',hz⟩ := mem_iUnion.mp hz
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz'⟩
  have he : p i = z := congrArg Subtype.val hi
  exact ⟨i,by rw [he]; exact hz⟩

lemma bump_diff (r : ℝ) (p x y : E) :
    |max (r - td x p) 0 - max (r - td y p) 0| ≤ td x y := by
  refine (abs_max_sub_max_le_abs _ _ _).trans (abs_le.mpr ?_)
  have h₁ := td_triangle x y p
  have h₂ := td_triangle y x p
  rw [td_comm y x] at h₂
  constructor <;> linarith only [h₁,h₂]

theorem partition (r : E → ℝ) (hr : ∀ p, 0 < r p) {β : ℝ} (hβ : β ∈ Ioc (0:ℝ) 1) :
    ∃ (n : ℕ) (p : Fin n → E) (W : Fin n → Potential) (L : ℝ),
      0 < L ∧ (∀ u, ∑ j, W j u = 1) ∧
      (∀ j, Periodic3 (W j) ∧ Continuous (W j) ∧ HolderBound (W j) β L ∧ ∀ u, ‖W j u‖ ≤ L) ∧
      ∀ j u, W j u ≠ 0 → td u (p j) < r (p j) := by
  classical
  obtain ⟨n,p,hcover⟩ := finite_cover r hr
  let V : Fin n → Potential := fun i x => max (r (p i) - td x (p i)) 0
  let S : Potential := fun x => ∑ i, V i x
  have hv (i x) : 0 ≤ V i x := le_max_right _ _
  have hl (i x) : V i x ≤ S x :=
    Finset.single_le_sum (f := fun j => V j x) (fun j _ => hv j x) (Finset.mem_univ _)
  have vp (i) : Periodic3 (V i) := fun x y he => by simp only [V,td,he]
  have sp : Periodic3 S := fun x y he =>
    Finset.sum_congr rfl fun i _ => vp i x y he
  have vc (i) : Continuous (V i) := ((continuous_const (y := r (p i))).sub (td_fix_right (p i))).max (continuous_const (y := (0:ℝ)))
  have sc : Continuous S := continuous_finsetSum _ fun i _ => vc i
  have spos (x : E) (hx : x ∈ cube) : 0 < S x := by
    obtain ⟨i,hi⟩ := hcover x hx
    exact lt_of_lt_of_le ((sub_pos.mpr hi).trans_le (le_max_left _ _)) (hl i x)
  obtain ⟨m,hm,hmin⟩ := isCompact_cube.exists_forall_le' sc.continuousOn spos
  have hS (x) : m ≤ S x := (hmin _ (rep_mem (proj x))).trans_eq (sp _ _ (proj_rep _))
  have hs' (x) := hm.trans_le (hS x)
  let W : Fin n → Potential := fun i x => V i x / S x
  let L := max 1 ((1+(n:ℝ))/m)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨n,p,W,L,one_pos.trans_le hL,?_,?_,?_⟩
  · intro u
    unfold W
    rw [← Finset.sum_div]
    exact div_self (hs' u).ne'
  · intro i
    refine ⟨fun x y he => by simp only [W,vp i x y he,sp x y he],
      (vc i).div sc (fun x => (hs' x).ne'),?_,?_⟩
    · intro x y
      have hxy (j) : |V j x-V j y| ≤ td x y :=
        bump_diff (r (p j)) (p j) x y
      have hsum : |S x-S y| ≤ n*td x y := by
        unfold S
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact (Finset.sum_le_sum (fun j _ => hxy j)).trans_eq (by simp)
      rw [Real.norm_eq_abs]
      refine (fraction hm (hS x) (hs' y) (hv i y) (hl i y) (hxy i) hsum).trans ?_
      have hd : td x y ≤ td x y ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (td_nonneg x y) (td_le_one x y) hβ.1.le hβ.2
      exact mul_le_mul (le_max_right _ _) hd (td_nonneg _ _) (zero_le_one.trans hL)
    · intro u
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ W i u from div_nonneg (hv i u) (hs' u).le)]
      exact ((div_le_one (hs' u)).mpr (hl i u)).trans hL
  · intro i u h
    by_contra! h'
    exact h (by simp [W,V,max_eq_right (sub_nonpos.mpr h')])

end ColdSheet.Three.Bootstrap
