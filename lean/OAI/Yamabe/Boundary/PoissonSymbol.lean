module

public import OAI.Yamabe.Boundary.PoissonRate
public import OAI.Yamabe.Boundary.TorusJetDefs
public import OAI.Yamabe.Sobolev.CompactEmbedding
import Mathlib.Tactic.Module

namespace OAI

/-!
Boundary symbol acting on amplitudes of Poisson extensions.
-/

public section
noncomputable section
namespace Yamabe.Boundary.Poisson

open Sobolev TorusJet TorusCap

variable {E F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  (σ : Fin 4 → E →L[ℝ] F)
  (r : ℝ)

def sym (m : ℕ) : Edge (m+1) E →L[ℝ] Edge m F :=
  (muDrop m).toContinuousLinearMap.comp
    (r • Modes.map (σ 0) + bhat (fun j => σ j.succ) (m+1))

def rem (m : ℕ) : Edge (m+1) E →L[ℝ] Edge m F :=
  (Modes.map (σ 0)).comp (Modes.lower (by push_cast; linarith))

def tangential (k : Fin 3 → ℤ) : E →L[ℝ] F :=
  ∑ j : Fin 3, freq k (Hexagonal.e j) • σ j.succ

lemma tangential_apply (k) (v) : tangential σ k v =
    ∑ j : Fin 3, freq k (Hexagonal.e j) • σ j.succ v := by
  simp [tangential, sum_apply]

private lemma tangential_neg (k) (v) : tangential σ (-k) v = -(tangential σ k v) := by
  simp [tangential_apply, Finset.sum_neg_distrib]

private lemma coef_sym (m) (y : Edge (m+1) E) (k) :
    (sym σ r m y).coef k =
      (r * mu k) • σ 0 (y.coef k) - tangential σ k (y.coef (-k)) := by
  change (muDrop m
    (r • Modes.map (σ 0) y + bhat (fun j => σ j.succ) (m+1) y)).coef k = _
  rw [coef_muDrop]
  simp only [Modes.coef_add, Modes.coef_smul, Modes.coef_map, Pi.add_apply,
    Pi.smul_apply, coef_bhat]
  rw [smul_add, smul_smul, mul_comm _ r, sub_eq_add_neg _ (tangential σ k _)]
  refine congrArg (HAdd.hAdd _) ?_
  rw [Finset.smul_sum, tangential_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, mul_neg, mul_div_cancel₀ _ (mu_pos k).ne', neg_smul]

lemma sym_single (m k) (v : E) :
    sym σ r m (Modes.single k v) =
      Modes.single k ((r * mu k) • σ 0 v) +
      Modes.single (-k) (tangential σ k v) := by
  apply Modes.ext
  funext j
  rw [coef_sym, Modes.coef_add, Pi.add_apply, sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : j = k
    · simp [h]
    · simp [Modes.coef_single_of_ne h]
  · by_cases h : j = -k
    · simp [h, tangential_neg]
    · simp [Modes.coef_single_of_ne h,
        Modes.coef_single_of_ne (show -j ≠ k by rwa [Ne, neg_eq_iff_eq_neg])]

lemma rem_single (m k) (v : E) :
    rem σ m (Modes.single k v) = Modes.single k (σ 0 v) := by
  apply Modes.ext
  funext j
  by_cases h : j = k
  · simp [rem, h]
  · simp [rem, Modes.coef_single_of_ne h]

lemma compact_rem [FiniteDimensional ℝ E] (m) : IsCompactOperator (rem σ m) :=
  (Modes.isCompactOperator_lower (by push_cast; linarith)).clm_comp (Modes.map (σ 0))

lemma ext_single {m} {S T : Edge m E →L[ℝ] I}
    (h : ∀ k (v : E), S (Modes.single k v) = T (Modes.single k v)) : S = T := by
  refine ContinuousLinearMap.ext (fun y => ?_)
  exact (S.hasSum y.hasSum_single).unique
    ((T.hasSum y.hasSum_single).congr_fun (fun k => h k _))

lemma compact_sym (m) (b : Fin 3 → E →L[ℝ] E)
    (hb : ∀ i v, σ 0 (b i v) = σ i.succ v)
    (a : I →L[ℝ] Edge (m+1) E)
    (ha : IsCompactOperator
      ((r • ContinuousLinearMap.id ℝ _ + bhat b (m+1)).comp a)) :
    IsCompactOperator ((sym σ r m).comp a) := by
  have e : sym σ r m =
      ((muDrop m).toContinuousLinearMap.comp (Modes.map (σ 0))).comp
        (r • ContinuousLinearMap.id ℝ _ + bhat b (m+1)) := by
    refine ContinuousLinearMap.ext (fun y => ?_)
    simp only [sym, ContinuousLinearMap.comp_apply]
    refine congrArg _ (Modes.ext (funext fun k => ?_))
    simp [coef_bhat, hb]
  rw [e]
  exact ha.clm_comp ((muDrop m).toContinuousLinearMap.comp (Modes.map (σ 0)))

/-! ### Symbol square -/

variable (τ : Fin 4 → F →L[ℝ] E)
  (h : ∀ i j v, τ i (σ j v) + τ j (σ i v) =
    if i = j then -(2:ℝ) • v else 0)
include h

private lemma normal_sq (v) : τ 0 (σ 0 v) = -v := by
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 by norm_num)
  simpa [two_smul ℝ, neg_smul] using h 0 0 v

private lemma tangential_cross (k v) :
    τ 0 (tangential σ k v) + tangential τ k (σ 0 v) = 0 := by
  rw [tangential_apply, tangential_apply, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by
    rw [map_smul, ← smul_add, h, ite_eq_right (Ne.symm (Fin.succ_ne_zero j)), smul_zero]

private lemma tangential_sq (k v) :
    tangential τ k (tangential σ k v) = (1 - mu k ^ 2) • v := by
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 by norm_num)
  dsimp only
  let q i := freq k (Hexagonal.e i)
  let S (i j : Fin 3) := (q i * q j) • τ i.succ (σ j.succ v)
  have e : tangential τ k (tangential σ k v) = ∑ i, ∑ j, S i j := by
    rw [tangential_apply τ]
    simp [S, q, tangential_apply, Finset.smul_sum, smul_smul]
  have pair (i j) : S i j + S j i = if i = j then q i ^ 2 • (-(2:ℝ) • v) else 0 := by
    unfold S
    rw [mul_comm (q j), ← smul_add, h]
    by_cases hij : i = j <;> simp [hij, sq]
  calc
    _ = ∑ i, ∑ j, (S i j + S j i) := by
      rw [e, two_smul]
      simp only [Finset.sum_add_distrib]
      exact congrArg (HAdd.hAdd _) Finset.sum_comm
    _ = (∑ i, q i ^ 2) • (-(2:ℝ) • v) := by
      simp_rw [pair]
      rw [Finset.sum_smul]
      simp
    _ = _ := by
      unfold q
      rw [mu_sq]
      module

private lemma coef_sym_sq (hr : r^2 = 1) (m) (y : Edge (m+2) E) (k) :
    (sym τ r m (sym σ r (m+1) y)).coef k = -y.coef k := by
  simp only [coef_sym, mu_neg, tangential_neg, neg_neg, map_sub, map_smul, map_neg]
  rw [normal_sq σ τ h, tangential_sq σ τ h,
      eq_neg_of_add_eq_zero_left (tangential_cross σ τ h k _)]
  rw [smul_sub, smul_smul, ← sq, mul_pow, hr]
  module

lemma compact_sym_sq [FiniteDimensional ℝ E] (hr : r^2 = 1) (m) :
    IsCompactOperator ((sym τ r m).comp (sym σ r (m+1))) := by
  have lt : (m : ℝ) - 1/2 < ((m+2 : ℕ) : ℝ) - 1/2 := by push_cast; linarith
  have e : (sym τ r m).comp (sym σ r (m+1)) = -Modes.lower lt.le := by
    refine ContinuousLinearMap.ext (fun y => Modes.ext (funext fun k => ?_))
    simpa using coef_sym_sq σ r τ h hr m y k
  rw [e]
  exact (Modes.isCompactOperator_lower lt).neg

omit h

lemma compact_pre_mod {A B : E →L[ℝ] F}
    (hAB : IsCompactOperator (A - B : E →L[ℝ] F))
    (f : I →L[ℝ] E) (hB : IsCompactOperator (B.comp f)) :
    IsCompactOperator (A.comp f) := by
  have e : A.comp f = (A-B).comp f + B.comp f := by
    ext
    simp
  rw [e]
  exact (hAB.comp_clm f).add hB

lemma compact_post_mod {A B : E →L[ℝ] F}
    (hAB : IsCompactOperator (A - B : E →L[ℝ] F))
    (g : F →L[ℝ] I) (hB : IsCompactOperator (g.comp B)) :
    IsCompactOperator (g.comp A) := by
  have e : g.comp A = g.comp (A-B) + g.comp B := by
    ext
    simp
  rw [e]
  exact (hAB.clm_comp g).add hB

end Yamabe.Boundary.Poisson

end

end

end OAI
