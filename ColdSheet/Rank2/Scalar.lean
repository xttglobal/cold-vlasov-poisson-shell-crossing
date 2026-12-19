/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
PROVED.md entry 27, Steps 1 and 2 of `notes/c0-rank2.md`, and Lemma 8 of `notes/h3-birth/any-rank2.md`:
the scalar differential inequalities along one label, on [0, T).

  θ = (log J)′,  θ′ ≤ 1 − θ²/3                      ⟹  (T − t) θ(t) ≥ −3 − √3 (T − t)          (1.4)
  θ = (log J)′,  s = (log w)′,  θ′ ≤ 1 − s²         ⟹  (T − t) θ + log(T − t) + log J − 2 log w + (T − t)²/2
                                                        is nonincreasing                          (Step 2)
  θ = (log J)′,  θ′ ≤ 1 − 1/J − θ²/3, θ(0) ≤ −m < 0 ⟹  (m/3) sinh t < 1 as long as J > 0         (Lemma 8)

Step 2 of the note integrates and uses Cauchy–Schwarz; here the same bound comes from one monotone quantity.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open Set Real

namespace ColdSheet.Rank2

/-- A function continuous on [a, b] with nonpositive derivative inside satisfies f b ≤ f a. -/
theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hn : ∀ t ∈ Ioo a b, f' t ≤ 0) : f b ≤ f a := by
  have h : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact hn t ht
  exact h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- x cosh x ≤ (1 + x) sinh x for x ≥ 0. -/
theorem mul_cosh_le {x : ℝ} (hx : 0 ≤ x) : x * cosh x ≤ (1 + x) * sinh x := by
  have h1 : x ≤ sinh x := self_le_sinh_iff.mpr hx
  have h2 : cosh x - sinh x = exp (-x) := cosh_sub_sinh x
  have h3 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 hx]

/-- **(1.4)**, finite-horizon form: if θ = (log J)′ and θ′ ≤ 1 − θ²/3 on [t, T'], then
(T' − t) θ(t) ≥ −3 − √3 (T' − t). The comparison function is sinh((T' − ·)/√3). -/
theorem theta_lower_aux {J θ θ' : ℝ → ℝ} {t T' : ℝ} (ht : t < T')
    (hJc : ContinuousOn J (Icc t T')) (hθc : ContinuousOn θ (Icc t T'))
    (hpos : ∀ u ∈ Icc t T', 0 < J u)
    (hJ : ∀ u ∈ Ioo t T', HasDerivAt J (J u * θ u) u)
    (hθ : ∀ u ∈ Ioo t T', HasDerivAt θ (θ' u) u)
    (hR : ∀ u ∈ Ioo t T', θ' u ≤ 1 - θ u ^ 2 / 3) :
    -3 - √3 * (T' - t) ≤ (T' - t) * θ t := by
  set κ : ℝ := 1 / √3 with hκ
  have h3 : (0 : ℝ) < √3 := by positivity
  have hκ0 : 0 < κ := by positivity
  have hκ2 : κ ^ 2 = 1 / 3 := by rw [hκ, div_pow, sq_sqrt (by norm_num)]; norm_num
  set r : ℝ → ℝ := fun u => exp (log (J u) / 3) with hr
  set h : ℝ → ℝ := fun u => r u * (θ u / 3 * sinh (κ * (T' - u)) + κ * cosh (κ * (T' - u))) with hh
  have hlogc : ContinuousOn (fun u => log (J u)) (Icc t T') :=
    hJc.log fun u hu => (hpos u hu).ne'
  have hrc : ContinuousOn r (Icc t T') := (hlogc.div_const 3).rexp
  have hcont : ContinuousOn h (Icc t T') := by
    apply hrc.mul
    apply ContinuousOn.add
    · exact (hθc.div_const 3).mul (Continuous.continuousOn (by fun_prop))
    · exact Continuous.continuousOn (by fun_prop)
  have hder : ∀ u ∈ Ioo t T', HasDerivAt h
      (r u * sinh (κ * (T' - u)) * ((θ' u - (1 - θ u ^ 2 / 3)) / 3)) u := by
    intro u hu
    have hJu := hpos u ⟨hu.1.le, hu.2.le⟩
    have h1 : HasDerivAt r (r u * (θ u / 3)) u := by
      have := (((hJ u hu).log hJu.ne').div_const 3).exp
      refine this.congr_deriv ?_
      simp only [hr]; field_simp
    have h2 : HasDerivAt (fun u => κ * (T' - u)) (-κ) u := by
      have := ((hasDerivAt_id' u).const_sub T').const_mul κ
      refine this.congr_deriv (by ring)
    have h4 := h1.mul ((((hθ u hu).div_const 3).mul h2.sinh).add (h2.cosh.const_mul κ))
    refine h4.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (-(r u * sinh (κ * (T' - u)))) * hκ2
  have hle := le_of_deriv_nonpos ht.le hcont hder (by
    intro u hu
    have : 0 ≤ sinh (κ * (T' - u)) := sinh_nonneg_iff.mpr (mul_nonneg hκ0.le (by linarith [hu.2]))
    have h5 : 0 < r u := exp_pos _
    have := hR u hu
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith)
  have hend : 0 < h T' := by
    simp only [hh, sub_self, mul_zero, sinh_zero, cosh_zero, zero_add, mul_one]
    exact mul_pos (exp_pos _) hκ0
  have hpos' : 0 < θ t / 3 * sinh (κ * (T' - t)) + κ * cosh (κ * (T' - t)) :=
    pos_of_mul_pos_right (hend.trans_le hle) (exp_pos _).le
  set x := κ * (T' - t) with hx
  have hx0 : 0 < x := mul_pos hκ0 (by linarith)
  have hs : 0 < sinh x := sinh_pos_iff.mpr hx0
  have hc := mul_cosh_le hx0.le
  -- multiply by (T' − t) and use x cosh x ≤ (1 + x) sinh x
  have h6 : 0 < ((T' - t) * θ t / 3 + (1 + x)) * sinh x := by
    have h7 : 0 < (T' - t) * (θ t / 3 * sinh x + κ * cosh x) := mul_pos (by linarith) hpos'
    have h8 : (T' - t) * (θ t / 3 * sinh x + κ * cosh x)
        = (T' - t) * θ t / 3 * sinh x + x * cosh x := by rw [hx]; ring
    rw [h8] at h7
    nlinarith
  have h9 : 0 < (T' - t) * θ t / 3 + (1 + x) := pos_of_mul_pos_left h6 hs.le
  have h10 : 3 * x = √3 * (T' - t) := by
    have e : 3 * κ = √3 := by
      have : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
      have h0 : √3 ≠ 0 := by positivity
      rw [hκ, mul_one_div, div_eq_iff h0, this]
    rw [hx, ← mul_assoc, e]
  linarith

/-- **(1.4)** on [0, T): τθ ≥ −3 − √3 τ with τ = T − t, if J stays positive on the whole of [0, T). -/
theorem theta_lower {J θ θ' : ℝ → ℝ} {T : ℝ}
    (hJc : ContinuousOn J (Ico 0 T)) (hθc : ContinuousOn θ (Ico 0 T))
    (hpos : ∀ u ∈ Ico 0 T, 0 < J u)
    (hJ : ∀ u ∈ Ioo 0 T, HasDerivAt J (J u * θ u) u)
    (hθ : ∀ u ∈ Ioo 0 T, HasDerivAt θ (θ' u) u)
    (hR : ∀ u ∈ Ioo 0 T, θ' u ≤ 1 - θ u ^ 2 / 3) {t : ℝ} (ht : t ∈ Ico 0 T) :
    -3 - √3 * (T - t) ≤ (T - t) * θ t := by
  have hlim : ∀ T' ∈ Ioo t T, 0 ≤ (T' - t) * θ t + 3 + √3 * (T' - t) := by
    intro T' hT'
    have hs : Icc t T' ⊆ Ico 0 T := fun u hu => ⟨ht.1.trans hu.1, hu.2.trans_lt hT'.2⟩
    have ho : Ioo t T' ⊆ Ioo 0 T := fun u hu => ⟨ht.1.trans_lt hu.1, hu.2.trans hT'.2⟩
    have := theta_lower_aux hT'.1 (hJc.mono hs) (hθc.mono hs) (fun u hu => hpos u (hs hu))
      (fun u hu => hJ u (ho hu)) (fun u hu => hθ u (ho hu)) (fun u hu => hR u (ho hu))
    linarith
  have hcl : ∀ x ∈ closure (Ioo t T), 0 ≤ (x - t) * θ t + 3 + √3 * (x - t) := by
    intro x hx
    have hc : IsClosed {x : ℝ | 0 ≤ (x - t) * θ t + 3 + √3 * (x - t)} :=
      isClosed_le continuous_const (by fun_prop)
    exact closure_minimal (fun y hy => hlim y hy) hc hx
  have := hcl T (by rw [closure_Ioo ht.2.ne]; exact ⟨ht.2.le, le_rfl⟩)
  linarith

/-- **Step 2, the monotone quantity.** If (log J)′ = θ, (log w)′ = s and θ′ ≤ 1 − s² on (0, t₁), t₁ < T, then
(T − t)θ + log(T − t) + log J − 2 log w + (T − t)²/2 is not larger at t₁ than at 0. -/
theorem monotone_quantity {J w θ θ' s : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hT : t₁ < T)
    (hJc : ContinuousOn J (Icc 0 t₁)) (hwc : ContinuousOn w (Icc 0 t₁)) (hθc : ContinuousOn θ (Icc 0 t₁))
    (hJpos : ∀ u ∈ Icc 0 t₁, 0 < J u) (hwpos : ∀ u ∈ Icc 0 t₁, 0 < w u)
    (hJ : ∀ u ∈ Ioo 0 t₁, HasDerivAt J (J u * θ u) u)
    (hw : ∀ u ∈ Ioo 0 t₁, HasDerivAt w (w u * s u) u)
    (hθ : ∀ u ∈ Ioo 0 t₁, HasDerivAt θ (θ' u) u)
    (hR : ∀ u ∈ Ioo 0 t₁, θ' u ≤ 1 - s u ^ 2) :
    (T - t₁) * θ t₁ + log (T - t₁) + log (J t₁) - 2 * log (w t₁) + (T - t₁) ^ 2 / 2
      ≤ T * θ 0 + log T + log (J 0) - 2 * log (w 0) + T ^ 2 / 2 := by
  have key := le_of_deriv_nonpos
    (f := fun u => (T - u) * θ u + log (T - u) + log (J u) - 2 * log (w u) + (T - u) ^ 2 / 2)
    (f' := fun u => (T - u) * θ' u - 1 / (T - u) - 2 * s u - (T - u)) ht₁ ?_ ?_ ?_
  · simpa using key
  · have hτ : ∀ u ∈ Icc 0 t₁, T - u ≠ 0 := fun u hu => by linarith [hu.2]
    have c1 : ContinuousOn (fun u : ℝ => T - u) (Icc 0 t₁) := Continuous.continuousOn (by fun_prop)
    exact ((((c1.mul hθc).add (c1.log hτ)).add (hJc.log fun u hu => (hJpos u hu).ne')).sub
      ((hwc.log fun u hu => (hwpos u hu).ne').const_mul 2 |>.congr fun u _ => rfl)).add
      ((c1.pow 2).div_const 2)
  · intro u hu
    have hu' : u ∈ Icc 0 t₁ := ⟨hu.1.le, hu.2.le⟩
    have hτ : T - u ≠ 0 := by linarith [hu.2]
    have d1 : HasDerivAt (fun u : ℝ => T - u) (-1) u := by simpa using (hasDerivAt_id' u).const_sub T
    have hJu := (hJpos u hu').ne'
    have hwu := (hwpos u hu').ne'
    have := ((((d1.mul (hθ u hu)).add (d1.log hτ)).add ((hJ u hu).log hJu)).sub
      (((hw u hu).log hwu).const_mul 2)).add ((d1.pow 2).div_const 2)
    refine this.congr_deriv ?_
    field_simp
    ring
  · intro u hu
    have hτ : 0 < T - u := by linarith [hu.2]
    have h1 := mul_le_mul_of_nonneg_left (hR u hu) hτ.le
    have h2 : 0 ≤ (T - u) * (s u + 1 / (T - u)) ^ 2 := by positivity
    have h3 : (T - u) * (s u + 1 / (T - u)) ^ 2 = (T - u) * s u ^ 2 + 2 * s u + 1 / (T - u) := by
      field_simp
      ring
    linarith

/-- **Step 2, scalar form of J ≥ cτ.** With a = J/w ≥ α at time t₁, J(0) = w(0) = 1 and θ(0) ≤ Θ:
J(t₁) ≥ α² exp(−(3 + √3 T + T Θ + T²/2)) (T − t₁)/T. -/
theorem J_lower_scalar {J w θ θ' s : ℝ → ℝ} {T t₁ α Θ : ℝ} (ht₁ : 0 ≤ t₁) (hT : t₁ < T) (hα : 0 < α)
    (hJc : ContinuousOn J (Ico 0 T)) (hwc : ContinuousOn w (Ico 0 T)) (hθc : ContinuousOn θ (Ico 0 T))
    (hJpos : ∀ u ∈ Ico 0 T, 0 < J u) (hwpos : ∀ u ∈ Ico 0 T, 0 < w u)
    (hJ : ∀ u ∈ Ioo 0 T, HasDerivAt J (J u * θ u) u)
    (hw : ∀ u ∈ Ioo 0 T, HasDerivAt w (w u * s u) u)
    (hθ : ∀ u ∈ Ioo 0 T, HasDerivAt θ (θ' u) u)
    (hRs : ∀ u ∈ Ioo 0 T, θ' u ≤ 1 - s u ^ 2) (hRθ : ∀ u ∈ Ioo 0 T, θ' u ≤ 1 - θ u ^ 2 / 3)
    (hJ0 : J 0 = 1) (hw0 : w 0 = 1) (hΘ : θ 0 ≤ Θ) (ha : α * w t₁ ≤ J t₁) :
    α ^ 2 * exp (-(3 + √3 * T + T * Θ + T ^ 2 / 2)) * ((T - t₁) / T) ≤ J t₁ := by
  have hT0 : 0 < T := ht₁.trans_lt hT
  have hs : Icc 0 t₁ ⊆ Ico 0 T := fun u hu => ⟨hu.1, hu.2.trans_lt hT⟩
  have ho : Ioo 0 t₁ ⊆ Ioo 0 T := fun u hu => ⟨hu.1, hu.2.trans hT⟩
  have hm := monotone_quantity ht₁ hT (hJc.mono hs) (hwc.mono hs) (hθc.mono hs)
    (fun u hu => hJpos u (hs hu)) (fun u hu => hwpos u (hs hu)) (fun u hu => hJ u (ho hu))
    (fun u hu => hw u (ho hu)) (fun u hu => hθ u (ho hu)) (fun u hu => hRs u (ho hu))
  have hl := theta_lower hJc hθc hJpos hJ hθ hRθ ⟨ht₁, hT⟩
  have hJ1 := hJpos t₁ ⟨ht₁, hT⟩
  have hw1 := hwpos t₁ ⟨ht₁, hT⟩
  have hτ : 0 < T - t₁ := by linarith
  rw [hJ0, hw0, log_one] at hm
  have hb : log α + log (w t₁) ≤ log (J t₁) := by
    rw [← log_mul hα.ne' hw1.ne']
    exact log_le_log (by positivity) ha
  have h3 : (0 : ℝ) ≤ √3 := by positivity
  have hfin : 2 * log α - (3 + √3 * T + T * Θ + T ^ 2 / 2) + (log (T - t₁) - log T) ≤ log (J t₁) := by
    have e1 : T * θ 0 ≤ T * Θ := mul_le_mul_of_nonneg_left hΘ hT0.le
    have e2 : √3 * (T - t₁) ≤ √3 * T := mul_le_mul_of_nonneg_left (by linarith) h3
    have e3 : 0 ≤ (T - t₁) ^ 2 / 2 := by positivity
    linarith
  rw [← exp_log hJ1]
  calc α ^ 2 * exp (-(3 + √3 * T + T * Θ + T ^ 2 / 2)) * ((T - t₁) / T)
      = exp (2 * log α - (3 + √3 * T + T * Θ + T ^ 2 / 2) + (log (T - t₁) - log T)) := by
        have e1 : exp (log (T - t₁) - log T) = (T - t₁) / T := by
          rw [exp_sub, exp_log hτ, exp_log hT0]
        have e2 : exp (2 * log α) = α ^ 2 := by rw [two_mul, exp_add, exp_log hα, sq]
        rw [exp_add, e1, sub_eq_add_neg (2 * log α), exp_add, e2]
    _ ≤ exp (log (J t₁)) := exp_le_exp.mpr hfin

/-- **Lemma 8 of `any-rank2.md`, scalar form, with a sharper time.** If J(0) = 1, θ(0) ≤ −m and
θ′ ≤ 1 − 1/J − θ²/3 while J > 0, then (m/3) sinh t < 1 as long as J > 0 on [0, t].
(r = J^{1/3} has r″ ≤ (r − r^{−2})/3 ≤ r − 1, so r ≤ 1 − (m/3) sinh t.) -/
theorem crossing_scalar {J θ θ' : ℝ → ℝ} {t m : ℝ} (ht : 0 ≤ t)
    (hJc : ContinuousOn J (Icc 0 t)) (hθc : ContinuousOn θ (Icc 0 t))
    (hpos : ∀ u ∈ Icc 0 t, 0 < J u)
    (hJ : ∀ u ∈ Ioo 0 t, HasDerivAt J (J u * θ u) u)
    (hθ : ∀ u ∈ Ioo 0 t, HasDerivAt θ (θ' u) u)
    (hR : ∀ u ∈ Ioo 0 t, θ' u ≤ 1 - 1 / J u - θ u ^ 2 / 3)
    (hJ0 : J 0 = 1) (hm : θ 0 ≤ -m) : m / 3 * sinh t < 1 := by
  set r : ℝ → ℝ := fun u => exp (log (J u) / 3) with hr
  have hrpos : ∀ u, 0 < r u := fun u => exp_pos _
  have hr3 : ∀ u ∈ Icc 0 t, r u ^ 3 = J u := fun u hu => by
    simp only [hr]
    rw [← exp_nat_mul]
    have : ((3 : ℕ) : ℝ) * (log (J u) / 3) = log (J u) := by push_cast; ring
    rw [this, exp_log (hpos u hu)]
  have hrc : ContinuousOn r (Icc 0 t) :=
    ((hJc.log fun u hu => (hpos u hu).ne').div_const 3).rexp
  have hr0 : r 0 = 1 := by simp [hr, hJ0]
  have hrd : ∀ u ∈ Ioo 0 t, HasDerivAt r (r u * (θ u / 3)) u := by
    intro u hu
    have hJu := hpos u ⟨hu.1.le, hu.2.le⟩
    refine ((((hJ u hu).log hJu.ne').div_const 3).exp).congr_deriv ?_
    simp only [hr]; field_simp
  -- first integration: e^u (r′ − (r − 1)) is nonincreasing
  have step1 : ∀ u ∈ Icc 0 t, exp u * (r u * (θ u / 3) - (r u - 1)) ≤ -m / 3 := by
    intro v hv
    have hsub : Icc 0 v ⊆ Icc 0 t := Icc_subset_Icc le_rfl hv.2
    have h := le_of_deriv_nonpos (f := fun u => exp u * (r u * (θ u / 3) - (r u - 1)))
      (f' := fun u => exp u * (r u * (θ' u / 3 + θ u ^ 2 / 9) - (r u - 1))) hv.1 ?_ ?_ ?_
    · refine h.trans ?_
      simp only [exp_zero, hr0]
      linarith
    · exact (continuous_exp.continuousOn).mul (((hrc.mono hsub).mul ((hθc.mono hsub).div_const 3)).sub
        ((hrc.mono hsub).sub continuousOn_const))
    · intro u hu
      have hu' : u ∈ Ioo 0 t := ⟨hu.1, hu.2.trans_le hv.2⟩
      have := (hasDerivAt_exp u).mul (((hrd u hu').mul ((hθ u hu').div_const 3)).sub
        ((hrd u hu').sub_const 1))
      refine this.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    · intro u hu
      have hu' : u ∈ Ioo 0 t := ⟨hu.1, hu.2.trans_le hv.2⟩
      have hru := hrpos u
      have hJu : J u = r u ^ 3 := (hr3 u ⟨hu'.1.le, hu'.2.le⟩).symm
      have h1 := hR u hu'
      rw [hJu] at h1
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      have h2 : r u * (θ' u / 3 + θ u ^ 2 / 9) ≤ r u * ((1 - 1 / r u ^ 3) / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hru.le
      have h3 : r u * ((1 - 1 / r u ^ 3) / 3) - (r u - 1)
          = -((r u - 1) ^ 2 * (2 * r u + 1)) / (3 * r u ^ 2) := by
        field_simp; ring
      have h4 : -((r u - 1) ^ 2 * (2 * r u + 1)) / (3 * r u ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg (sq_nonneg (r u - 1)) hru.le, sq_nonneg (r u - 1)])
          (by positivity)
      linarith
  -- second integration: e^{−u}(r − 1) + (m/3) e^{−u} sinh u is nonincreasing
  have h := le_of_deriv_nonpos (f := fun u => exp (-u) * (r u - 1 + m / 3 * sinh u))
    (f' := fun u => exp (-u) * (r u * (θ u / 3) - (r u - 1) + m / 3 * exp (-u))) ht ?_ ?_ ?_
  · simp only [neg_zero, exp_zero, sinh_zero, hr0] at h
    have h5 : r t - 1 + m / 3 * sinh t ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos (exp_pos (-t)) hcon
      linarith
    linarith [hrpos t]
  · exact (Continuous.continuousOn (by fun_prop)).mul
      ((hrc.sub continuousOn_const).add (Continuous.continuousOn (by fun_prop)))
  · intro u hu
    have := ((hasDerivAt_neg' u).exp).mul (((hrd u hu).sub_const 1).add ((hasDerivAt_sinh u).const_mul (m / 3)))
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    have hcs : cosh u - sinh u = exp (-u) := cosh_sub_sinh u
    linear_combination (exp (-u) * (m / 3)) * hcs
  · intro u hu
    have h1 := step1 u ⟨hu.1.le, hu.2.le⟩
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    have h2 : exp (-u) * (exp u * (r u * (θ u / 3) - (r u - 1))) = r u * (θ u / 3) - (r u - 1) := by
      rw [← mul_assoc, ← exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (-u)).le
    rw [h2] at h3
    linarith

end ColdSheet.Rank2
