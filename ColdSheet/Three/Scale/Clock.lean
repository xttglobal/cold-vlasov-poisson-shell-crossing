/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.ClockMoment
import ColdSheet.Three.Scale.ClockScale

/-! # Openness with an inverse three-halves power of the Jacobian floor

On a compact prefix the floor stays positive. On the remaining interval the
rank bootstrap gives a linear floor in the time to the test point. Integrating
the resulting inverse square root controls the change in the deformation. -/
noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace ColdSheet.Three.Density

variable {K : Field} {Γ φ ψ : Potential} {X Y : Sheet} {T τ a t η C κ e c D : ℝ}

private lemma root_short (he : 0 < e) (D L : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ Ico 0 r, u * D + 2*L*√u < e := by
  let f := fun u : ℝ => u * D + 2*L*√u
  have hc : Continuous f := (continuous_id'.mul continuous_const).add
    (continuous_const.mul Real.continuous_sqrt)
  have h₀ : f 0 < e := by simpa [f] using he
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds h₀))
  refine ⟨r,hr,fun u hu => h (y := u) ?_⟩
  rw [dist_zero_right,Real.norm_of_nonneg hu.1]
  exact hu.2

private theorem root_terminal_rank (hg : IsGreen Γ K) (hY : Classical K ψ Y (Ico 0 T))
    (hest : RootScales K X τ η C) (hC : 0 ≤ C) (hκ : 0 < κ)
    (ha : a ∈ Ioo 0 τ) (haT : a < T)
    (he : 0 < e) (hη : 6*e ≤ η)
    (hx : seminorm (Y.x a) ≤ D) (hv : seminorm (Y.v a) ≤ D)
    (hsmall : ∀ u ∈ Ico 0 (T-a),
      u * D + 2*(32*C / (κ * √κ) * (2 + (D+e))^2)*√u < e)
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
  refine lt_of_le_of_lt (root_displacement_bound hY.1 ha.1 ht
    (L := 32*C / (κ * √κ) * (2+(D+e))^2) ?_) ?_
  · intro s hs
    have hs' : s ∈ Ico 0 T := ⟨ha.1.le.trans hs.1,hs.2.trans ht.2⟩
    have hb' := hb s (Ico_subset_Icc_self hs)
    have hj := hh s ⟨hs'.1,hs.2⟩
    refine root_moment_force hg hY hest hC hκ (Ioo_subset_Ico_self ha) hs'
      (fun q => (hnear s hs' hb' q).trans hη) ?_ hj.1 hj.2
    exact add_le_add le_rfl ((seminorm_le_add (hl s hs') (hl a ha') (hc s hs') (hc a ha')).trans
      (add_le_add hx hb'))
  · exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ht.1))
      le_rfl) (hsmall (t-a) ⟨sub_nonneg.mpr ht.1,sub_lt_sub_right ht.2 a⟩)

private theorem root_open_at (hg : IsGreen Γ K) (hφ : InG K φ) (hX : Classical K φ X (Ico 0 τ))
    (hi : Inputs X τ) (hτ : 0 < τ) (hl : Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] τ) (𝓝 0))
    (hη : 0 < η) (hC : 0 < C) (hest : RootScales K X τ η C) :

    ∃ r : ℝ, 0 < r ∧ ∀ ψ, SmoothMeanZero ψ → bNorm (ψ - φ) < r → InG K ψ := by
  obtain ⟨D,hD,hbound⟩ := reference_seminorm hX hi
  obtain ⟨b,hb,hrank⟩ := reference_margin hφ hX hi
  let c := b/2
  have hc : 0 < c := half_pos hb
  let e := min η c / 6
  have he : 0 < e := div_pos (lt_min hη hc) (by norm_num)
  have he' : 6*e ≤ η ∧ 6*e ≤ c := by
    rw [show 6*e = min η c by unfold e; ring]
    exact ⟨min_le_left _ _,min_le_right _ _⟩
  have hD' : 0 < D+e := add_pos hD he
  obtain ⟨κ,hκ,hdet⟩ := prefix_det (tidalIdentity hg) (add_pos hτ zero_lt_one) hD'.le hc
  let L := 32*C / (κ * √κ) * (2 + (D+e+e))^2
  obtain ⟨w,hw,hsm⟩ := root_short he (D+e) L
  obtain ⟨a,ha,d,hd,hrem⟩ := short_remainder hX hφ.1.1.2.1 (tidalIdentity hg) hτ
    (lt_min zero_lt_one hw) hl
  obtain ⟨r,hr,hclose⟩ := compact_dependence_root hg hφ hX hi hη hC hest
    a ha (min e (d/3)) (lt_min he (by positivity))
  obtain ⟨r₀,hr₀,hdat⟩ := datum_open hφ.1
  refine ⟨min r₀ r,lt_min hr₀ hr,?_⟩
  intro ψ hψ hnorm
  have hdψ := hdat ψ hψ (lt_min_iff.mp hnorm).1
  refine ⟨hdψ,c,1,hc,zero_lt_one,?_⟩
  intro T Y hY t ht q _
  have hclose' := hclose ψ hdψ (lt_min_iff.mp hnorm).2 Y T hY
  have hh (s : ℝ) (hs : s ∈ Ico 0 T) (hsa : s ≤ a) :=
    transfer_norms hX hY ⟨hs.1,hsa.trans_lt ha.2⟩ hs
      (hbound s ⟨hs.1,hsa.trans_lt ha.2⟩) (hclose' s hs hsa)
  have hsmall : 3 * min e (d/3) ≤ 3*e := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hpre (s : ℝ) (hs : s ∈ Ico 0 T) (hsa : s ≤ a) (p : E) : c ≤ σ₂ (A Y s p) := by
    have hw := sigma_sub_norm (A Y s p) (A X s p)
    rw [norm_sub_rev] at hw
    have hx : 2*c ≤ σ₂ (A X s p) := by
      rw [show 2*c = b by unfold c; ring]
      exact hrank s ⟨hs.1,hsa.trans_lt ha.2⟩ p
    linarith only [hw,hx,he,he'.2,hsmall,((hh s hs hsa).1 p).1]
  rcases le_or_gt t a with hta | hta
  · exact hpre t ht hta q
  have haT := hta.trans ht.2
  obtain ⟨hnear,hx,hv⟩ := hh a ⟨ha.1.le,haT⟩ le_rfl
  have hsd : 3 * min e (d/3) ≤ d := by linarith only [min_le_right e (d/3)]
  have hu := lt_min_iff.mp (hrem hY hψ.2.1 haT (fun p =>
    ⟨(hnear p).1.trans hsd,(hnear p).2.trans hsd⟩))
  have hD₀ := (hh 0 ⟨le_rfl,ha.1.trans haT⟩ ha.1.le).2.2
  have hDe := add_le_add (le_refl D) (min_le_left e (d/3))
  refine root_terminal_rank hg hY hest hC.le hκ ha haT he he'.1
    (hx.trans hDe) (hv.trans hDe) (fun u hu' => hsm u ⟨hu'.1,hu'.2.trans hu.2⟩)
    (fun p => (hnear p).1.trans hsmall)
    ?_ (fun s hs => hpre s ⟨hs.1,hs.2.trans haT⟩ hs.2.le) ?_ t ⟨hta.le,ht.2⟩ q
  · intro p
    apply le_trans _ (hrank a (Ioo_subset_Ico_self ha) p)
    exact (add_le_add le_rfl he'.2).trans_eq (by unfold c; ring)
  · intro u hu' hσ
    exact hdet hY hψ.2.1 hu'.2.le (by linarith only [hu'.2,hu.1,ha.2]) (hD₀.trans hDe) hσ

theorem openG_of_root_scales {Γ : Potential} {K : Field} (hg : IsGreen Γ K)
    (hscale : ∀ φ, InG K φ → ∀ X, Classical K φ X (Ico 0 (tStar K φ)) →
      Inputs X (tStar K φ) → ∃ η C r : ℝ, 0 < η ∧ 0 < C ∧ 0 < r ∧
      ∀ t ∈ Ico 0 (tStar K φ), ∀ Y : Field, Lift Y → ContDiff ℝ ∞ Y → Function.Bijective Y →
      (∀ q, ‖fderiv ℝ Y q - A X t q‖ ≤ η) → ∀ l ∈ Ioc (0 : ℝ) 1,
      (∀ q, l ≤ jac Y q) → ∀ j, scale j < r →
        modulus (F K Y) (scale j) ≤ C / (l * Real.sqrt l) * (2 + seminorm Y) * envelope Y (scale j)) :
    OpenG K := by
  intro φ hφ
  obtain ⟨X,hX,hi⟩ := before_crossing hg φ hφ
  obtain ⟨_,hT,Y,hY,hlim⟩ := firstCrossing_complete hg φ hφ.1
  have hlim' : Tendsto (fun t => ⨅ q, J X t q) (𝓝[<] (tStar K φ)) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have he := (classicalAgreement hg _ _ _ _ hY hX t
      (Ioo_subset_Ico_self ht) (Ioo_subset_Ico_self ht)).1
    simp only [J,A,he]
  obtain ⟨η,C,r,hη,hC,hr,h⟩ := hscale φ hφ X hX hi
  obtain ⟨B,hB,hest⟩ := root_scales_all hg hC hr h
  exact root_open_at hg hφ hX hi hT hlim' hη hB hest

end ColdSheet.Three.Density
