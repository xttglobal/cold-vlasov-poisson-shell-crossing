/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ColdSheet.Three.Scale.Tensor
import ColdSheet.Three.Density.Large

noncomputable section
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
namespace ColdSheet.Three.Scale
open Density Geometry

variable {C M l : ℝ} {n k j : ℕ} {q u v : E} {Y : Field}

variable {R m : ℝ} {N : ℕ}

structure Slab (M m R : ℝ) : Prop where
  pos : 0 < m
  bound : 0 < R
  op : ∀ L : Mat, ‖L‖ ≤ 3*M → m ≤ σ₂ L →
      ‖recover L‖ ≤ R ∧ ∀ T : Mat, ‖T‖ ≤ 3*M → m ≤ σ₂ T →
        ‖recover L - recover T‖ ≤ R * ‖L-T‖

def Ranked (Y : Field) (m : ℝ) (N : ℕ) :=
  ∀ (q : E) (k : ℕ), N ≤ k → m ≤ σ₂ (slope Y q k)

def endpoint (Y : Field) (q : E) (N k : ℕ) : Mat := B k Y q • contact (slope Y q (max N k))

lemma endpoint_le (h : Model Y l M n) (b : Bounds C) (s : Slab M m R) (a : Ranked Y m N)
    (k : ℕ) (q : E) : ‖endpoint Y q N k‖ ≤ 8*C/l*R := by
  have ho := (s.op _ (slope_bound h q _) (a q _ (le_max_left N k))).1
  rw [endpoint,norm_smul]
  exact mul_le_mul (B_bound h b k q) (contact_le ho) (norm_nonneg _) ((norm_nonneg _).trans
    (B_bound h b k q))

lemma slope_env (h : Model Y l M n) (q : E) (k : ℕ) :
    ‖slope Y q k - slope Y q (k+1)‖ ≤ 6*env Y k := by
  have hh := (env_small h.lift h.smooth (show k ≤ k+1 by omega)).trans
    (mul_le_of_le_one_left (env_nonneg _ _) (blur_le_one _ _))
  have he : scale (k+1) / scale k = 1/2 := by
    have hk := scale_pos k
    rw [scale_succ]
    field_simp
  rw [he] at hh
  rw [norm_sub_rev]
  exact (slope_inc h q k).trans (by linarith only [hh])

lemma endpoint_sub (h : Model Y l M n) (a : Ranked Y m N) (s : Slab M m R)
    (hk : N ≤ k) (q : E) :
    D k Y q - (endpoint Y q N (k+1) - endpoint Y q N k) =
      tangent (slope Y q k) ((D k Y q).comp (slope Y q k)) +
      B (k+1) Y q • (contact (slope Y q k) - contact (slope Y q (k+1))) := by
  rw [← D_split h k q _ (s.pos.trans_le (a q k hk)),endpoint,endpoint,
    max_eq_right hk,max_eq_right (show N ≤ k+1 by omega)]
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,sub_smul,smul_sub]
  abel

lemma charge_high (h : Model Y l M n) (b : Bounds C) (s : Slab M m R) (a : Ranked Y m N)
    (hk : N ≤ k) (q : E) :
    ‖D k Y q - (endpoint Y q N (k+1) - endpoint Y q N k)‖ ≤
      (432*M*C*R + 48*C*R)/l * loss n * env Y k := by
  have ho := s.op _ (slope_bound h q _) (a q k hk)
  have hd := contact_sub (ho.2 _ (slope_bound h q _) (a q (k+1) (by omega)))
  have hr := s.bound
  have hc := b.pos
  have hl := h.pos
  have he := env_nonneg Y k
  rw [endpoint_sub h a s hk]
  refine (norm_add_le _ _).trans (le_trans (b :=
    R * (3 * (144*M*C/l * loss n * env Y k)) + (8*C/l * (R * (6*env Y k))) * loss n)
    (add_le_add ((tangent_le ho.1 _).trans
      (mul_le_mul_of_nonneg_left (project h b k q) hr.le)) ?_) (le_of_eq ?_))
  · rw [norm_smul]
    refine (mul_le_mul (B_bound h b _ _) (hd.trans
      (mul_le_mul_of_nonneg_left (slope_env h _ _) hr.le)) (norm_nonneg _) (by positivity)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_loss n)
  · ring

lemma charge_low (h : Model Y l M n) (b : Bounds C) (s : Slab M m R) (a : Ranked Y m N)
    (hk : k ≤ N) (q : E) :
    ‖D k Y q - (endpoint Y q N (k+1) - endpoint Y q N k)‖ ≤
      ((8*C + 16*C*R)/scale N)/l * loss n * env Y k := by
  have hr := s.bound
  have hc := b.pos
  have hl := h.pos
  have hs := scale_pos N
  have he : scale N ≤ env Y k := (scale_anti hk).trans
    ((le_add_of_nonneg_left (modulus_nonneg _ (scale_pos k).le)).trans
      (envelope_self (summable_lift h.lift h.smooth) k))
  refine (norm_sub_le _ _).trans ((add_le_add (D_bound h b k q) ((norm_sub_le _ _).trans
    (add_le_add (endpoint_le h b s a _ _) (endpoint_le h b s a _ _)))).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (le_mul_of_one_le_right (show 0 ≤ ((8*C + 16*C*R)/scale N)/l by positivity) (one_loss n))
    he hs.le (by have := loss_pos n; positivity))
  field_simp
  <;> ring

end ColdSheet.Three.Scale
