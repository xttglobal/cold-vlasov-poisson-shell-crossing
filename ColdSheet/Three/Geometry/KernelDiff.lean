/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Geometry.LinearSoft
import ColdSheet.Three.Geometry.LinearBound

/-! # Differences of the kernel and the tidal tensor at a common scale -/
noncomputable section
open Set Metric
namespace ColdSheet.Three.Geometry

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → G}
  {C M d r ε : ℝ} {x y : E} {K : Field} {χ : Potential}

lemma local_decay (j : ℕ) (hd : Differentiable ℝ g) (hp : Periodic3 g)
    (hder : ∀ z a, 0 < a → a ≤ ε + td z 0 → ‖fderiv ℝ g z‖ ≤ C / a^(j+1))
    (hr : 0 < r) (hx : r ≤ ε + td x 0) (hxy : td x y ≤ r/2) :
    ‖g x - g y‖ ≤ C/(r/2)^(j+1) * td x y := by
  obtain ⟨z,hz,hdist⟩ := nearest y x
  rw [td_comm y x] at hdist
  have hbound (w) (hw : w ∈ closedBall x (r/2)) : ‖fderiv ℝ g w‖ ≤ C/(r/2)^(j+1) := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have hh := (td_le_norm_sub w x).trans hw
    rw [td_comm] at hh
    exact hder w _ (half_pos hr) (by linarith only [hx,hh,td_triangle x w 0])
  have he := (convex_closedBall x (r/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hd p) hbound (mem_closedBall_self (half_pos hr).le)
    (show z ∈ closedBall x (r/2) by rw [mem_closedBall,dist_eq_norm,hdist]; exact hxy)
  rwa [hp z y hz,hdist,norm_sub_rev] at he

lemma decay_diff (j : ℕ) (hd : Differentiable ℝ g) (hp : Periodic3 g)
    (hC : 0 < C) (hM : 0 ≤ M)
    (hsize : ∀ z a, 0 < a → a ≤ ε + td z 0 → ‖g z‖ ≤ C / a^j)
    (hder : ∀ z a, 0 < a → a ≤ ε + td z 0 → ‖fderiv ℝ g z‖ ≤ C / a^(j+1))
    (hr : 0 < r) (hx : r ≤ ε + td x 0) (hy : r ≤ ε + td y 0)
    (hd0 : 0 < d) (hxy : td x y ≤ M*d) :
    ‖g x - g y‖ ≤ (C*(2+4*M+2^(j+1)*M)) * min 1 (d/r) / r^j := by
  have hcrude : ‖g x - g y‖ ≤ (C*2)/r^j := by
    refine (norm_sub_le _ _).trans ((add_le_add (hsize x r hr hx) (hsize y r hr hy)).trans_eq ?_)
    ring
  have hpj := pow_pos hr j
  rcases le_total 1 (d/r) with hs|hs
  · rw [min_eq_left hs,mul_one]
    refine hcrude.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) hpj.le)
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 4*M)).trans
      (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right hs]
  by_cases hb : td x y ≤ r/2
  · have hh := local_decay j hd hp hder hr hx hb
    have hM' : 2^(j+1)*M ≤ 2 + 4*M + 2^(j+1)*M := le_add_of_nonneg_left (by positivity)
    refine (hh.trans (mul_le_mul_of_nonneg_left hxy (by positivity))).trans ?_
    rw [div_pow,pow_succ r]
    calc
      _ = C*(2^(j+1)*M)*(d/r)/r^j := by field_simp
      _ ≤ _ := by gcongr
  · have hle : 2 ≤ (2 + 4*M + 2^(j+1)*M)*(d/r) := by
      have h₂ : 2 ≤ 4*M*(d/r) := by
        rw [← mul_div_assoc,le_div_iff₀ hr]
        linarith only [hxy,not_le.mp hb]
      exact h₂.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
          (le_add_of_nonneg_right (by positivity))) (by positivity))
    rw [mul_assoc C]
    exact hcrude.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) hpj.le)

/-- A common constant for both difference estimates. -/
theorem kernel_diff (hk : Periodic3 K) (hs : SoftBounds K χ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
      let G := softened K χ ε
      ∀ x r, 0 < r → r ≤ ε + td x 0 →
      ‖G x‖ ≤ C/r^2 ∧ ‖fderiv ℝ G x‖ ≤ C/r^3 ∧
      ∀ y d, 0 < d → r ≤ ε + td y 0 → td x y ≤ M*d →
        ‖G x - G y‖ ≤ C * min 1 (d/r) / r^2 ∧
        ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ C * min 1 (d/r) / r^3 := by
  obtain ⟨C₀,h₀,hfirst⟩ := hs.2 0
  obtain ⟨C₁,h₁,hrest⟩ := scale_bounds hk hs
  let B := C₀ + C₁
  have hB : 0 < B := add_pos h₀ h₁
  let C := B*(2+4*M+16*M)
  have hC : B ≤ C := le_mul_of_one_le_right hB.le (by linarith only [hM])
  refine ⟨C,hB.trans_le hC,fun ε he => ?_⟩
  let G := softened K χ ε
  obtain ⟨hd,hp,hb⟩ := hrest ε he
  have h0 (x r) (hr : 0 < r) (hx : r ≤ ε + td x 0) : ‖G x‖ ≤ B/r^2 := by
    have ht := hfirst ε he x
    rw [norm_iteratedFDeriv_zero] at ht
    exact ht.trans (div_le_div₀ hB.le (le_add_of_nonneg_right h₁.le)
      (pow_pos hr _) (pow_le_pow_left₀ hr.le hx 2))
  have h1 (x r) (hr : 0 < r) (hx : r ≤ ε + td x 0) : ‖fderiv ℝ G x‖ ≤ B/r^3 :=
    (hb x r hr hx).1.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left h₀.le) (by positivity))
  have h2 (x r) (hr : 0 < r) (hx : r ≤ ε + td x 0) : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ B/r^4 :=
    (hb x r hr hx).2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left h₀.le) (by positivity))
  intro _ x r hr hx
  refine ⟨(h0 x r hr hx).trans (div_le_div_of_nonneg_right hC (by positivity)),
    (h1 x r hr hx).trans (div_le_div_of_nonneg_right hC (by positivity)),fun y d hd' hy hxy => ?_⟩
  have h8 : B*(2+4*M+2^(2+1)*M) ≤ C := by
    unfold C
    exact mul_le_mul_of_nonneg_left (by norm_num; linarith only [hM]) hB.le
  refine ⟨(decay_diff 2 ((hs.1 ε he.1).differentiable (by simp)) (softened_periodic hk χ ε)
    hB hM h0 h1 hr hx hy hd' hxy).trans ?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity)) (by positivity)
  · have hh := decay_diff 3 hd hp hB hM h1 h2 hr hx hy hd' hxy
    norm_num at hh
    exact hh

end ColdSheet.Three.Geometry
