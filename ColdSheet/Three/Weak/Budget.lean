/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Weak.Variable
import ColdSheet.Three.Weak.Radius

/-! # Absolute remainder kernel for the comparison at two radii

The reference term is the monotone envelope of the inverse-square near
term and the quadratic Taylor remainder. The competitor term sees only
distances between the microscopic cut-off and ten times the radius. -/
noncomputable section
open MeasureTheory Set Filter Function Real
open scoped ENNReal
namespace ColdSheet.Three.Weak

def refCost (r d : ℝ) := min ((d^2)⁻¹) ((10 * min r 1)^2 * (d^4)⁻¹)
def rivalCost (κ r d : ℝ) := if κ < d ∧ d ≤ 10 * min r 1 then (d^2)⁻¹ else 0
def charge (κ r d e : ℝ) := refCost r d + rivalCost κ r e

theorem refCost_nonneg (r d : ℝ) : 0 ≤ refCost r d :=
  le_min (by positivity) (by positivity)

theorem rivalCost_nonneg (κ r d : ℝ) : 0 ≤ rivalCost κ r d := by
  unfold rivalCost
  split
  · positivity
  · exact le_rfl

theorem charge_nonneg (κ r d e : ℝ) : 0 ≤ charge κ r d e :=
  add_nonneg (refCost_nonneg _ _) (rivalCost_nonneg _ _ _)

theorem charge_mono {r s : ℝ} (hr : 0 < r) (hrs : min r 1 ≤ min s 1)
    (κ d e : ℝ) : charge κ r d e ≤ charge κ s d e := by
  have hm := mul_le_mul_of_nonneg_left hrs (by norm_num : (0:ℝ) ≤ 10)
  refine add_le_add (min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) (by positivity))) ?_
  unfold rivalCost
  split
  next h => rw [if_pos ⟨h.1,h.2.trans hm⟩]
  next => exact rivalCost_nonneg _ _ _

theorem measurable_charge {α : Type*} [MeasurableSpace α] {r d e : α → ℝ}
    (κ : ℝ) (hr : Measurable r) (hd : Measurable d) (he : Measurable e) :
    Measurable (fun a => charge κ (r a) (d a) (e a)) := by
  have hh : Measurable fun a => (10:ℝ)*min (r a) 1 :=
    (hr.min measurable_const).const_mul _
  have h₁ : Measurable (fun a => refCost (r a) (d a)) :=
    (hd.pow_const 2).inv.min ((hh.pow_const 2).mul (hd.pow_const 4).inv)
  have h₂ : Measurable (fun a => rivalCost κ (r a) (e a)) :=
    Measurable.ite ((measurableSet_lt measurable_const he).inter
      (measurableSet_le he hh)) (he.pow_const 2).inv measurable_const
  exact h₁.add h₂

def refPos (X : Sheet) (T s : ℝ) (γ : Trajectory) := X.x (clampTime T s) (label γ)

def pairCharge (X : Sheet) (T L r s : ℝ) (γ η : Trajectory) :=
  charge (exp (-12*L)) r (td (refPos X T s γ) (refPos X T s η))
    (torusDist (phase s γ).1 (phase s η).1)

def budget (X : Sheet) (T a t L : ℝ) (γ η : Trajectory) (r : ℝ) :=
  ∫⁻ s in Icc a t, ENNReal.ofReal (pairCharge X T L r s γ η)

variable {X : Sheet} {T a t L : ℝ}

theorem measurable_refPos (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T)) :
    Measurable (uncurry (refPos X T)) :=
  (continuous_on_clamp hT (regularity_continuousOn_x hr)).measurable.comp
    (measurable_fst.prodMk (measurable_label.comp measurable_snd))

private theorem measurable_pairDist {α : Type*} [MeasurableSpace α]
    {u v : α → E} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => td (u z) (v z)) := by
  have hm := measurable_torusDist.comp
    ((continuous_proj.measurable.comp hu).prodMk (continuous_proj.measurable.comp hv))
  simpa only [Function.comp_def,uncurry_def,td] using hm

private theorem measurable_rivalDist {α : Type*} [MeasurableSpace α]
    {s : α → ℝ} {γ η : α → Trajectory} (hs : Measurable s)
    (hγ : Measurable γ) (hη : Measurable η) :
    Measurable (fun z => torusDist (phase (s z) (γ z)).1 (phase (s z) (η z)).1) := by
  have hp := measurable_phase_pair.fst
  have h := measurable_torusDist.comp
    ((hp.comp (hs.prodMk hγ)).prodMk (hp.comp (hs.prodMk hη)))
  simpa only [Function.comp_def,uncurry_def] using h

private theorem measurable_referenceDist {α : Type*} [MeasurableSpace α]
    {s : α → ℝ} {γ η : α → Trajectory}
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (hs : Measurable s) (hγ : Measurable γ) (hη : Measurable η) :
    Measurable (fun z => td (refPos X T (s z) (γ z)) (refPos X T (s z) (η z))) := by
  have hx := measurable_refPos hT hr
  have ha : Measurable (fun z => refPos X T (s z) (γ z)) := hx.comp (hs.prodMk hγ)
  have hb : Measurable (fun z => refPos X T (s z) (η z)) := hx.comp (hs.prodMk hη)
  exact measurable_pairDist ha hb

theorem measurable_pairCharge {α : Type*} [MeasurableSpace α]
    {s r : α → ℝ} {γ η : α → Trajectory}
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T)) (L : ℝ)
    (hs : Measurable s) (hw : Measurable r) (hγ : Measurable γ) (hη : Measurable η) :
    Measurable (fun z => pairCharge X T L (r z) (s z) (γ z) (η z)) :=
  measurable_charge (exp (-12*L)) hw (measurable_referenceDist hT hr hs hγ hη)
    (measurable_rivalDist hs hγ hη)

theorem measurable_budget {α : Type*} [MeasurableSpace α]
    {r : α → ℝ} {γ η : α → Trajectory}
    (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T)) (a t L : ℝ)
    (hw : Measurable r) (hγ : Measurable γ) (hη : Measurable η) :
    Measurable (fun z => budget X T a t L (γ z) (η z) (r z)) := by
  have h := measurable_pairCharge hT hr L (measurable_snd (α := α) (β := ℝ))
    (hw.comp measurable_fst) (hγ.comp measurable_fst) (hη.comp measurable_fst)
  exact h.ennreal_ofReal.lintegral_prod_right'

theorem budget_symm (X : Sheet) (T a t L : ℝ) (γ η : Trajectory) (r : ℝ) :
    budget X T a t L γ η r = budget X T a t L η γ r := by
  have he (x y : Torus) : torusDist x y = torusDist y x := by
    unfold torusDist
    simp_rw [dist_comm (x _) (y _)]
  unfold budget
  apply lintegral_congr
  intro s
  dsimp only [pairCharge]
  rw [Geometry.td_comm,he]

theorem budget_mono (X : Sheet) (T a t L : ℝ) (γ η : Trajectory) (r s : ℝ)
    (hr : 0 < r) (_hs : 0 < s) (hrs : min r 1 ≤ min s 1) :
    budget X T a t L γ η r ≤ budget X T a t L γ η s :=
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (charge_mono hr hrs _ _ _)

variable {μ : Measure Trajectory} [IsProbabilityMeasure μ]

def RowBound (X : Sheet) (μ : Measure Trajectory) (T a t L A : ℝ) : Prop :=
  ∀ᵐ γ ∂μ, ∀ r, radius X a t L γ ≤ r →
    (∫⁻ η, budget X T a t L γ η r ∂μ) ≤
      ENNReal.ofReal A * ENNReal.ofReal (L * log L) * ENNReal.ofReal r

theorem budget_norm (hT : 0 ≤ T) (hr : Regularity X (Icc 0 T))
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (hL : exp 1 ≤ L)
    (h2 : MemLp (running X a t) 2 μ) {A : ℝ} (hrow : RowBound X μ T a t L A) :
    eLpNorm' (pairTotal μ (budget X T a t L) (radius X a t L)) (1+1/log L) μ ≤
      transferCost * ENNReal.ofReal A * ENNReal.ofReal (mainCost (moment μ (running X a)) a L t) := by
  have hw := measurable_radius hr.2.2.2 ha hat ht L
  have hL₁ := (one_lt_exp_iff.mpr zero_lt_one).trans_le hL
  have h := variable_schur hL₁ (radius_floor X a t L) hw (budget_symm X T a t L)
    (budget_mono X T a t L)
    (fun x r => measurable_budget hT hr a t L measurable_const measurable_const measurable_id)
    (measurable_budget hT hr a t L (hw.comp measurable_snd) measurable_fst measurable_snd) hrow
  refine h.trans ?_
  rw [← mul_assoc, mul_assoc (transferCost * _)]
  exact mul_le_mul_right (radius_norm hr.2.2.2 ha hat ht h2 hL) _

end ColdSheet.Three.Weak
