/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Window.Smooth
import ColdSheet.Three.Early.GlobalHolder

/-! # A uniform continuation step at a fixed softening -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace ColdSheet.Three.Bootstrap
variable {w : Window} {R Y : Sheet} {K : Field} {φ : Potential} {T r s M : ℝ}

lemma advance_holder {f g : E → Mat} {a b B d : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hab : a ≤ b)
    (hg : HolderBound g b (3*B/4)) (hd : 0 ≤ d) (hsmall : 2*M*sqrt d ≤ B/4)
    (ht : ∀ p, ‖f p - g p‖ ≤ M*d)
    (hf : ∀ p q, ‖f p-f q‖ ≤ M*td p q) (hg' : ∀ p q, ‖g p-g q‖ ≤ M*td p q) :
    HolderBound f a B := by
  have he : HolderBound (f-g) a (B/4) := by
    intro p q
    have hx := td_nonneg p q
    have hl : min d (td p q) ≤ sqrt d * td p q ^ a := by
      have hh : min d (td p q) ≤ sqrt (d*td p q) :=
        Real.le_sqrt_of_sq_le (by
          rw [sq]
          exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hd hx) hd)
      rw [Real.sqrt_mul hd,Real.sqrt_eq_rpow (td p q)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hx (td_le_one _ _) ha ha') (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hx _))
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [Pi.sub_apply,Pi.sub_apply,mul_min_of_nonneg _ _ (by positivity),le_min_iff]
    constructor
    · rw [two_mul,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (ht p) (ht q))
    · rw [two_mul,add_mul,sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add (hf p q) (hg' p q))
  have h := Early.holder_sum he (Early.holder_weaken hg (by positivity) le_rfl ha hab)
  rwa [show B/4+3*B/4 = B by ring] at h

lemma finite_steps {P : ℝ → Prop} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha : P a) (hstep : ∀ u ∈ Icc a b, P u → ∀ t ∈ Icc u b, t-u ≤ δ → P t) :
    P b := by
  have h (n : ℕ) : ∀ t ∈ Icc a b, t ≤ a+n*δ → P t := by
    induction n with
    | zero =>
      intro t ht ht'
      rw [Nat.cast_zero,zero_mul,add_zero] at ht'
      rwa [le_antisymm ht' ht.1]
    | succ n ih =>
      intro t ht ht'
      by_cases hu : t ≤ a+n*δ
      · exact ih t ht hu
      have hu' := le_of_not_ge hu
      have hlu : a ≤ a+n*δ := le_add_of_nonneg_right (by positivity)
      have hu'' := hu'.trans ht.2
      refine hstep _ ⟨hlu,hu''⟩ (ih _ ⟨hlu,hu''⟩ le_rfl) t ⟨hu',ht.2⟩ ?_
      rw [Nat.cast_succ,add_mul,one_mul] at ht'
      linarith only [ht']
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  exact h n b ⟨hab,le_rfl⟩ (by linarith only [(div_lt_iff₀ hδ).mp hn])

/-- Bounds with slack factor c. Separate bounds on position and deformation
make it possible to propagate them without differentiating a supremum. -/
def Slice (K : Field) (R Y : Sheet) (w : Window) (t c : ℝ) : Prop :=
  (∀ q, ‖Y.x t q - R.x w.τ q‖ ≤ c*(w.C₀*w.h/2)) ∧
  (∀ q, ‖A Y t q - A R w.τ q‖ ≤ c*(w.C₀*w.h/2)) ∧
  (∀ q, ‖DV Y t q - DV R w.τ q‖ ≤ c*w.η) ∧
  (∀ q, ‖F K (Y.x t) q‖ ≤ c*w.BF) ∧
  HolderBound (A Y t) (w.α t) (c*w.BStar)

lemma slack {G : Type*} [NormedAddCommGroup G] {x y z : G} {m B : ℝ}
    (hx : ‖x-y‖ ≤ m) (hy : ‖y-z‖ ≤ 3/4*B) (hm : m ≤ B/4) : ‖x-z‖ ≤ 1*B :=
  (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by linarith only [hx,hy,hm])

theorem advance (hT : 0 < T) (hy : SmoothSheet K φ Y (Icc 0 T))
    (hp : 0 < w.C₀*w.h) (hη : 0 < w.η) (hF : 0 < w.BF) (hB : 0 < w.BStar) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t-u| ≤ d →
      0 ≤ w.α t → w.α t ≤ 1/2 → w.α t ≤ w.α u →
      Slice K R Y w u (3/4) → Slice K R Y w t 1 := by
  obtain ⟨M,hM,hm⟩ := increments hT hy
  let b := min (w.C₀*w.h/2) (min w.η w.BF)
  have hb : 0 < b := lt_min (half_pos hp) (lt_min hη hF)
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun d : ℝ => M*d) (𝓝[>] 0) (𝓝 0) := by simpa using h0.const_mul M
  have hl : Tendsto (fun d : ℝ => 2*M*sqrt d) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.sqrt.const_mul (2*M)
  obtain ⟨d,hd,hd₁,hd₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).and
    ((ht.eventually (gt_mem_nhds (by positivity : 0 < b/4))).and
    (hl.eventually (gt_mem_nhds (by positivity : 0 < w.BStar/4))))).exists
  refine ⟨d,hd.1,?_⟩
  intro u hu t ht htu ha ha' hau hs
  have hs' := (mul_le_mul_of_nonneg_left htu hM.le).trans (le_of_lt hd₁)
  have hp' := hs'.trans (div_le_div_of_nonneg_right
    (show b ≤ w.C₀*w.h/2 from min_le_left _ _) (by norm_num))
  have hη' := hs'.trans (div_le_div_of_nonneg_right
    (show b ≤ w.η from (min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
  have hf' := hs'.trans (div_le_div_of_nonneg_right
    (show b ≤ w.BF from (min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
  have ha₀ (q) : ‖A Y t q - A Y u q‖ ≤ M*|t-u| := by
    simpa only [td_self,add_zero] using (hm t ht u hu q q).2.1
  refine ⟨fun q => slack (hm t ht u hu q q).1 (hs.1 q) hp',
    fun q => slack (ha₀ q) (hs.2.1 q) hp',
    fun q => slack (hm t ht u hu q q).2.2.1 (hs.2.2.1 q) hη',?_,?_⟩
  · intro q
    have hh := (hm t ht u hu q q).2.2.2
    exact (norm_le_norm_sub_add _ (F K (Y.x u) q)).trans
      (by linarith only [hh,hs.2.2.2.1 q,hf'])
  · rw [one_mul]
    have h := hs.2.2.2.2
    rw [show 3/4*w.BStar = 3*w.BStar/4 by ring] at h
    refine advance_holder hM.le hB.le ha ha' hau h hd.1.le (le_of_lt hd₂)
      (fun p => (ha₀ p).trans (mul_le_mul_of_nonneg_left htu hM.le)) ?_ ?_
    · intro p q
      simpa only [sub_self,abs_zero,zero_add] using (hm t ht t ht p q).2.1
    · intro p q
      simpa only [sub_self,abs_zero,zero_add] using (hm u hu u hu p q).2.1

end ColdSheet.Three.Bootstrap
