/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Density.Continuity
import ColdSheet.Three.Density.Moment
import ColdSheet.Three.Density.Besov
import ColdSheet.Three.Density.Bootstrap
import ColdSheet.Three.Before.Inverse

/-! # The last interval in Section 12

Bootstrap only the second-difference seminorm of Y(t) − Y(a). This single
continuous quantity controls the derivative, the rank margin and the
seminorm entering the force estimate. -/
noncomputable section
open Set
open scoped ContDiff
namespace ColdSheet.Three.Density

variable {K : Field} {Γ ψ : Potential} {X Y : Sheet} {T τ a t η C κ e c D : ℝ}

lemma moment_force (hg : IsGreen Γ K) (hY : Classical K ψ Y (Ico 0 T))
    (hest : BesovEstimate K X τ η C) (hC : 0 ≤ C) (hκ : 0 < κ)
    (ha : a ∈ Icc 0 τ) {s : ℝ} (hs : s ∈ Ico 0 T)
    (hnear : ∀ p, ‖A Y s p - A X a p‖ ≤ η)
    (hD : 2 + seminorm (Y.x s) ≤ D)
    (hl : κ * (t-s) ∈ Ioc (0:ℝ) 1) (hdet : ∀ q, κ * (t-s) ≤ J Y s q) :
    (∃ M : ℝ, ∀ p, ‖F K (Y.x s) p‖ ≤ M) ∧
    Summable (fun j => modulus (F K (Y.x s)) (scale j)) ∧
    (t-s)*seminorm (F K (Y.x s)) ≤ C / κ * D^2 := by
  have hy := (hY.1.2.1 s hs).1
  have hc := slice_smooth hY.1.2.2.1 hs
  have hi := hy.bijective hc (hY.2 s hs)
  obtain ⟨M,hM⟩ := force_bounded hg.2.1 hg.2.2.2.1 hl.1 hy hc hi.1 hdet
  obtain ⟨hscale,hb⟩ := hest a ha _ hy hc hi hnear _ hl hdet
  have hsum := envelope_summable _ (summable_lift hy hc)
  have hf := hsum.mul_left (C / (κ * (t-s)) * (2 + seminorm (Y.x s)))
  refine ⟨⟨M,fun p => (hM p).2⟩,Summable.of_nonneg_of_le
    (fun j => modulus_nonneg _ (scale_pos j).le) hscale hf,?_⟩
  have hd := pos_of_mul_pos_right hl.1 hκ.le
  have hn := Real.iSup_nonneg (fun p => norm_nonneg (fderiv ℝ (F K (Y.x s)) p))
  have h₁ := (le_add_of_nonneg_right hn).trans hb
  refine (mul_le_mul_of_nonneg_left h₁ hd.le).trans ?_
  rw [← mul_assoc, show (t-s)*(C/(κ*(t-s))) = C/κ by field_simp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_two (seminorm_nonneg _)) hD _) (div_nonneg hC hκ.le)

lemma displacement_bootstrap (hY : SmoothSheet K ψ Y (Ico 0 T))
    (ha : 0 < a) (he : 0 < e)
    (hstep : ∀ t ∈ Ico a T, (∀ s ∈ Icc a t, seminorm (Y.x s - Y.x a) ≤ e) →
      seminorm (Y.x t - Y.x a) < e) :
    ∀ t ∈ Ico a T, seminorm (Y.x t - Y.x a) < e := by
  intro t ht
  let f := fun s (_ : E) => seminorm (Y.x s - Y.x a)
  have hc : ContinuousOn (Function.uncurry f) (Icc a t ×ˢ cube) :=
    (continuous_displacement hY ha.le ht.1 ht.2).comp continuousOn_fst (fun _ h => h.1)
  have hz : seminorm (0 : Field) = 0 := by
    have hm (j : ℕ) : modulus (0 : Field) (scale j) = 0 := by
      apply le_antisymm _ (modulus_nonneg _ (scale_pos j).le)
      exact modulus_le _ (scale_pos j) fun _ _ _ => by simp [secondDiff]
    simp only [seminorm,hm,tsum_zero]
  have h₀ (q : E) (_ : q ∈ cube) : f a q < e := by simpa [f,hz] using he
  exact uniform_bootstrap hc h₀ (fun u hu h _ _ => hstep u ⟨hu.1,hu.2.trans_lt ht.2⟩
    (fun s hs => h s hs _ (rep_mem 0))) t (right_mem_Icc.mpr ht.1) _ (rep_mem 0)

theorem terminal_rank (hg : IsGreen Γ K) (hY : Classical K ψ Y (Ico 0 T))
    (hest : BesovEstimate K X τ η C) (hC : 0 ≤ C) (hκ : 0 < κ)
    (ha : a ∈ Ioo 0 τ) (haT : a < T)
    (he : 0 < e) (hη : 6*e ≤ η)
    (hx : seminorm (Y.x a) ≤ D) (hv : seminorm (Y.v a) ≤ D)
    (hsmall : (T-a) * (D + C / κ * (2 + (D+e))^2) < e)
    (h₀ : ∀ q, ‖A Y a q - A X a q‖ ≤ 3*e)
    (hr : ∀ q, c + 6*e ≤ σ₂ (A X a q))
    (hearly : ∀ s ∈ Ico 0 a, ∀ q, c ≤ σ₂ (A Y s q))
    (hlower : ∀ t ∈ Ico a T, (∀ s ∈ Ico 0 t, ∀ q, c ≤ σ₂ (A Y s q)) →
      ∀ s ∈ Ico 0 t, κ * (t-s) ∈ Ioc (0:ℝ) 1 ∧ ∀ q, κ * (t-s) ≤ J Y s q) :
    ∀ t ∈ Ico a T, ∀ q, c ≤ σ₂ (A Y t q) := by
  have ha' : a ∈ Ico 0 T := ⟨ha.1.le,haT⟩
  have hl (s : ℝ) (hs : s ∈ Ico 0 T) := (hY.1.2.1 s hs).1
  have hc (s : ℝ) (hs : s ∈ Ico 0 T) := slice_smooth hY.1.2.2.1 hs
  have hnear (s : ℝ) (hs : s ∈ Ico 0 T) (h : seminorm (Y.x s - Y.x a) ≤ e) (q : E) :
      ‖A Y s q - A X a q‖ ≤ 6*e := by
    have hd := derivative_displacement (displacement_periodic (hl s hs) (hl a ha'))
      (hc s hs) (hc a ha') q
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A Y a q) _).trans ?_
    change ‖A Y s q - A Y a q‖ ≤ _ at hd
    linarith only [hd,h,h₀ q]
  have hrank (s : ℝ) (hs : s ∈ Ico 0 T) (h : seminorm (Y.x s - Y.x a) ≤ e) (q : E) :
      c ≤ σ₂ (A Y s q) := by
    have hw := sigma_sub_norm (A Y s q) (A X a q)
    rw [norm_sub_rev] at hw
    linarith only [hw,hr q,hnear s hs h q]
  suffices h : ∀ t ∈ Ico a T, seminorm (Y.x t - Y.x a) < e from
    fun t ht => hrank t ⟨ha.1.le.trans ht.1,ht.2⟩ (h t ht).le
  apply displacement_bootstrap hY.1 ha.1 he
  intro t ht hb
  have hh := hlower t ht (fun s hs q => by
    rcases lt_or_ge s a with hsa | hsa
    · exact hearly s ⟨hs.1,hsa⟩ q
    · exact hrank s ⟨hs.1,hs.2.trans ht.2⟩ (hb s ⟨hsa,hs.2.le⟩) q)
  refine lt_of_le_of_lt (displacement_bound hY.1 ha.1 ht
    (L := C / κ * (2+(D+e))^2) ?_) ?_
  · intro s hs
    have hs' : s ∈ Ico 0 T := ⟨ha.1.le.trans hs.1,hs.2.trans ht.2⟩
    have hb' := hb s (Ico_subset_Icc_self hs)
    have hj := hh s ⟨hs'.1,hs.2⟩
    refine moment_force hg hY hest hC hκ (Ioo_subset_Icc_self ha) hs'
      (fun q => (hnear s hs' hb' q).trans hη) ?_ hj.1 hj.2
    exact add_le_add le_rfl ((seminorm_le_add (hl s hs') (hl a ha') (hc s hs') (hc a ha')).trans
      (add_le_add hx hb'))
  · exact lt_of_le_of_lt (mul_le_mul (sub_le_sub_right ht.2.le a) (add_le_add hv le_rfl)
      (add_nonneg (seminorm_nonneg _) (mul_nonneg (div_nonneg hC hκ.le) (sq_nonneg _)))
      (sub_nonneg.mpr haT.le)) hsmall

end ColdSheet.Three.Density
