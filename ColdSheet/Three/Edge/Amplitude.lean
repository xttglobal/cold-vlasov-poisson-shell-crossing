/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Paired.Factor
import ColdSheet.Three.Edge.Time

/-! # Comparison of the weighted contact amplitudes on a pair of charts -/
noncomputable section
open Set
namespace ColdSheet.Three.Geometry.Paired

variable {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
  {f : ℝ → ℝ} {p q u v : E} {s a t ε b₀ B B' d C M : ℝ} {P Q : Mat}

private lemma amp_transport {x z : E} {D R F : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hR' : R ≤ 1) (hF : 0 ≤ F) (hQ : ‖Q‖ ≤ C) (hPQ : ‖P-Q‖ ≤ C*(D+F))
    (hx : ‖x‖ ≤ B*R) (ht : ‖x-z‖ ≤ B'*Real.sqrt M*(R*F)) :
    ‖P x-Q z‖ ≤ C*(1+Real.sqrt M)*(B+B')*(D+R*F) := by
  have h₁ : ‖P x-Q x‖ ≤ C*(B+B')*(D+R*F) := by
    have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB') hR)
    refine ((P-Q).le_of_opNorm_le hPQ x).trans
      ((mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ C*(D+F))).trans ?_)
    rw [show C*(D+F)*((B+B')*R) = C*(B+B')*(D*R+R*F) by ring]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_of_le_one_right hD hR') _) (by positivity)
  have h₂ : ‖Q x-Q z‖ ≤ C*Real.sqrt M*(B+B')*(D+R*F) := by
    rw [← map_sub]
    refine ((Q.le_of_opNorm_le hQ _).trans (mul_le_mul_of_nonneg_left ht hC.le)).trans ?_
    rw [show C*(B'*Real.sqrt M*(R*F)) = C*Real.sqrt M*B'*(R*F) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hB) (by positivity))
      (le_add_of_nonneg_left hD) (by positivity) (by positivity)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q x) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

private lemma amp_core (h : LinearData K χ X Y U w f t ε b₀ B B')
    (hs : s ∈ w.interval t) (ha : a ∈ w.interval t) (hd : 0 < d) (hdr : d ≤ td u p)
    (hM : 0 < M) (ht : |s-a| ≤ M*d/td u p) (hC : 0 < C)
    (hP : ‖P‖ ≤ C) (hQ : ‖Q‖ ≤ C) (hPQ : ‖P-Q‖ ≤ C*cost w s a d (td u p)) :
    ‖f s • P (U s p-U s u) - f a • Q (U a p-U a u)‖ ≤
      C*(2+M)*B*(min (weightSup w t f) (d/td u p) * td u p ^ w.α t) +
      C*(1+Real.sqrt M)*(B+B')*speedCost w t f d (td u p) := by
  have hB := h.2.2.1
  have hB' := h.2.2.2.1
  have hy := h.2.2.2.2.1
  have hr := hd.trans_le hdr
  have hr' := td_le_one u p
  have hm : max s a ∈ w.interval t := ⟨hs.1.trans (le_max_left _ _),max_le hs.2 ha.2⟩
  have hα := hy.2.2.2.1.le.trans (hy.2.2.2.2.2.2 _ hm).1.1
  have hU (z) (hz : z ∈ w.interval t) (hz' : z ≤ max s a) :
      ‖U z p-U z u‖ ≤ B*td u p ^ w.α (max s a) := by
    have hu := (h.2.2.2.2.2.2.2.1 _ hz).1 p u
    rw [td_comm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr' (hy.2.2.1 hz hm hz')) hB)
  have hval (z) (hz : z ∈ w.interval t) (hz' : z ≤ max s a) (A : Mat) (hA : ‖A‖ ≤ C) :
      ‖A (U z p-U z u)‖ ≤ C*(B*td u p ^ w.α t) := by
    refine (A.le_of_opNorm_le hA _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact (hU z hz hz').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr'
        (hy.2.2.1 hm (right_mem_Icc.mpr hy.1.1) hm.2)) hB)
  refine (amp_switch (hval s hs (le_max_left _ _) P hP) (hval a ha (le_max_right _ _) Q hQ) f s a).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right (amp_factor h hs ha hM hd hr ht)
      (by positivity : 0 ≤ C*(B*td u p ^ w.α t))).trans_eq (by ring)
  have hl := sub_nonneg.mpr ((Real.log_nonpos hd.le (hdr.trans hr')).trans zero_le_one)
  let F := (d/td u p)^(1/3:ℝ) * (1-Real.log d)
  have hF : 0 ≤ F := by unfold F; positivity
  have htime : ‖(U s p-U s u)-(U a p-U a u)‖ ≤
      B'*Real.sqrt M*(td u p ^ w.α (max s a)*F) := by
    refine (amp_time h hs ha p u).trans ?_
    rw [show B'*Real.sqrt |s-a| *td u p ^ w.α (max s a)*(1-Real.log (td u p)) =
      B'*td u p ^ w.α (max s a)*(Real.sqrt |s-a| *(1-Real.log (td u p))) by ring]
    exact (mul_le_mul_of_nonneg_left (amp_sqrt hM hd hdr hr' ht)
      (by positivity : 0 ≤ B'*td u p ^ w.α (max s a))).trans_eq (by unfold F; ring)
  have hi := amp_transport hC hB hB' (Real.rpow_nonneg hd.le (w.α (max s a)))
    (Real.rpow_nonneg hr.le (w.α (max s a))) (Real.rpow_le_one hr.le hr' hα)
    hF hQ hPQ (hU s hs (le_max_left _ _)) htime
  refine (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans ?_
  rw [mul_left_comm |f (max s a)|]
  exact mul_le_mul_of_nonneg_left (amp_speed h hm hd hdr hr') (by positivity)

private lemma amp_space (h : LinearData K χ X Y U w f t ε b₀ B B')
    (ha : a ∈ w.interval t) (hd : 0 < d) (hdr : d ≤ td u p)
    (hM : 0 < M) (hu : td u v ≤ M*d) (hC : 0 < C) (hQ : ‖Q‖ ≤ C) :
    ‖f a • Q (U a p-U a u) - f a • Q (U a p-U a v)‖ ≤
      C*(M+1)*(B+B')*speedCost w t f d (td u p) := by
  have hB := h.2.2.1
  have hB' := h.2.2.2.1
  have hy := h.2.2.2.2.1
  have hr := hd.trans_le hdr
  have hr' := td_le_one u p
  have ha' := (hy.2.2.2.2.2.2 a ha).1
  have hα : w.α a ∈ Icc (0:ℝ) 1 :=
    ⟨hy.2.2.2.1.le.trans ha'.1,ha'.2.trans (hy.2.2.2.2.1.le.trans (by norm_num))⟩
  have h₁ := near_rpow (show 1 ≤ M+1 by linarith only [hM]) hα (td_nonneg u v)
    (hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le)) hd
  have h₂ := ((h.2.2.2.2.2.2.2.1 _ ha).1 u v).trans
    (mul_le_mul (le_add_of_nonneg_right hB') h₁ (Real.rpow_nonneg (td_nonneg u v) _) (by positivity))
  have hl := sub_nonneg.mpr ((Real.log_nonpos hd.le (hdr.trans hr')).trans zero_le_one)
  have hw : |f a| * d ^ w.α a ≤ speedCost w t f d (td u p) := by
    refine le_trans ?_ (amp_speed h ha hd hdr hr')
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  rw [norm_sub_rev,← smul_sub,← map_sub,show U a p-U a v-(U a p-U a u) = U a u-U a v by abel,
    norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((Q.le_of_opNorm_le hQ _).trans
    (mul_le_mul_of_nonneg_left h₂ hC.le)) (abs_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C*(M+1)*(B+B')))
  exact le_of_eq (by ring)

lemma amplitude_comparison (i : Fin 3) {c N L H V : ℝ} (hc : 0 < c)
    (hN : 0 < N) (hL : 0 < L) (hM : 0 < M) (hH : 0 < H) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K : Field} {χ : Potential} {X Y : Sheet} {U : ℝ → Field} {w : Window}
      {f : ℝ → ℝ} {p q u v : E} {s a t ε b₀ B B' d b b' : ℝ},
      LinearData K χ X Y U w f t ε b₀ B B' → Regular Y w t N → w.BStar ≤ H →
      s ∈ w.interval t → a ∈ w.interval t →
      0 < d → d ≤ td u p → td p q ≤ d → td u v ≤ M*d →
      |s-a| ≤ M*d/td u p → td u p/2 ≤ td v q → td v q ≤ 2*td u p →
      Good i c (A Y a v) (velocity Y a v q) →
      |b| ≤ L → |b'| ≤ L → |b-b'| ≤ L*td u v/td u p →
      (b ≠ 0 → ‖(Y.v s p-Y.v s u)-(Y.v a p-Y.v a u)‖ ≤
        V*td u p*(d/td u p)^(1/3:ℝ)*(1-Real.log d)) →
      let j := det (derivative i Y p (s,u))/det (derivative i Y q (a,v))
      ‖b • meanTerm Y U f p (s,u) - j • (b' • meanTerm Y U f p (a,v))‖ ≤
        C*B*(min (weightSup w t f) (d/td u p) * td u p ^ w.α t) +
        C*(B+B')*speedCost w t f d (td u p) := by
  obtain ⟨C,hC,hcomp⟩ := factor_comparison i hc hN hL hM hH hV
  refine ⟨C*(2+M+Real.sqrt M),by positivity,?_⟩
  intro K χ X Y U w f p q u v s a t ε b₀ B B' d b b' h hR hB hs ha hd hdr hp hu ht he he' hg hb hb' hw hv
  obtain ⟨hP,hQ,hPQ⟩ := hcomp h.2.2.2.2.1 hR hB hs ha hd hdr hp hu ht he he' hg hb hb' hw hv
  have h₁ := amp_core h hs ha hd hdr hM ht hC hP hQ hPQ
  have h₂ := amp_space h ha hd hdr hM hu hC hQ
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  dsimp only [meanTerm]
  rw [smul_comm b (f s),smul_comm b' (f a),smul_comm _ (f a)]
  refine h₃.trans ?_
  rw [add_assoc,← add_mul,← add_mul,
    show C*(1+Real.sqrt M)+C*(M+1) = C*(2+M+Real.sqrt M) by ring]
  have hω : 0 ≤ weightSup w t f := Real.iSup_nonneg fun _ => abs_nonneg _
  have hr := hd.trans_le hdr
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.sqrt_nonneg M)) hC.le) h.2.2.1)
    (by positivity)) le_rfl

end ColdSheet.Three.Geometry.Paired
