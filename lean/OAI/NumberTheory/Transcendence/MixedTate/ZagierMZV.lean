/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# Zagier's Conjecture on Multiple Zeta Values

*References:*
- [Za94] Zagier, Don. "Values of zeta functions and their applications."
  First European Congress of Mathematics Paris, July 6–10, 1992: Vol. II: Invited Lectures (Part 2). Basel: Birkhäuser Basel, 1994.
- [Co18] Combariza, Germán AG. "A few conjectures about the multiple zeta values."
  ACM Communications in Computer Algebra 52.1 (2018): 11-20.
- [Te02] T. Terasoma. Mixed Tate motives and multiple zeta values. Invent. Math., 149(2):339–369, 2002.
- [DG05] P. Deligne and A. Goncharov. Groupes fondamentaux motiviques de Tate mixte. Ann. Sci.
  Ecole Norm. Sup. (4), 38(1):1–56, 2005.
- [OEIS A000931](https://oeis.org/A000931)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV

open Finset BigOperators

/--
The multiple zeta value $\zeta(s_1, s_2, \ldots, s_k)$, defined as
$$\zeta(s_1, \ldots, s_k) = \sum_{n_1 > n_2 > \cdots > n_k > 0}
\frac{1}{n_1^{s_1} n_2^{s_2} \cdots n_k^{s_k}}.$$
The argument is a list of positive natural numbers. The value is well-defined (i.e. the series
converges) when the first entry is at least 2, but we define it for all inputs.
For the empty list, `multiZeta [] = 1` (the empty product convention).
-/
noncomputable def multiZeta : List ℕ → ℝ
  | [] => 1
  | s :: rest => ∑' n : ℕ, (1 / (n + 1 : ℝ) ^ s) * multiZeta.aux rest n
where
  /-- Auxiliary function for `multiZeta`: computes the inner sum
  $\sum_{n_2 > \cdots > n_k > 0, n_2 < \text{bound}} \frac{1}{n_2^{s_2} \cdots n_k^{s_k}}$. -/
  aux : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: rest, bound => ∑ m ∈ Finset.range bound, (1 / (m + 1 : ℝ) ^ s) * aux rest m

/-- The *weight* of an MZV index $(s_1, \ldots, s_k)$ is $s_1 + \cdots + s_k$. -/
def weight (s : List ℕ) : ℕ := s.sum

/--
An MZV index is *admissible* if it is either empty or if the first entry is at least 2
and all entries are positive. The empty list convention ensures $\mathcal{Z}_0 = \mathbb{Q}$.
-/
def AdmissibleIndex : List ℕ → Prop
  | [] => True
  | s₁ :: rest => 1 < s₁ ∧ ∀ sᵢ ∈ rest, 0 < sᵢ

/-- The set of all MZV values of weight $n$. -/
def mzvSetOfWeight (n : ℕ) : Set ℝ :=
  multiZeta '' {s | AdmissibleIndex s ∧ weight s = n}

/-- The $\mathbb{Q}$-submodule of $\mathbb{R}$ spanned by all MZVs of weight $n$. -/
noncomputable def mzvSpanOfWeight (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (mzvSetOfWeight n)

/--
The conjectured Zagier dimension sequence $d_n$, defined by $d_0 = 1$, $d_1 = 0$, $d_2 = 1$,
and $d_n = d_{n-2} + d_{n-3}$ for $n \geq 3$.
-/
def zagierDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | (n + 3) => zagierDim (n + 1) + zagierDim n

open Hoffman.SeriesProof Filter Topology

/-- The two conventions put the largest summation index at opposite ends. -/
private lemma admissible_reverse (s : List ℕ) :
    Hoffman.Admissible s.reverse ↔ AdmissibleIndex s := by
  cases s with
  | nil => simp [AdmissibleIndex]
  | cons k s =>
    rw [List.reverse_cons, AdmissibleIndex]
    constructor
    · rintro ⟨hpos, hlast⟩
      exact ⟨hlast k (by simp), fun i hi => hpos i (by simp [hi])⟩
    · rintro ⟨hk, hs⟩
      constructor
      · intro i hi
        rcases List.mem_append.mp hi with h | h
        · exact hs i (List.mem_reverse.mp h)
        · exact (List.mem_singleton.mp h).symm ▸ (by omega : 0 < k)
      · intro i hi
        simp at hi
        omega

/-- The bounded inner sum is the Hoffman partial sum with the index reversed. -/
private lemma aux_eq (s : List ℕ) (n : ℕ) :
    multiZeta.aux s n = partialValue s.reverse.get n := by
  induction s generalizing n with
  | nil => exact (partialValue_empty _ _).symm
  | cons k s ih =>
    rw [List.reverse_cons]
    induction n with
    | zero => simp [multiZeta.aux, partial_append_zero]
    | succ n hn =>
      rw [multiZeta.aux] at hn
      rw [multiZeta.aux, sum_range_succ, hn, ih]
      rw [eq_add_of_sub_eq' (partial_append_diff s.reverse k n), one_div, mul_comm,
        div_eq_mul_inv]

private lemma multiZeta_eq {s : List ℕ} (hs : AdmissibleIndex s) :
    multiZeta s = Hoffman.mzv s.reverse := by
  cases s with
  | nil => simp [multiZeta]
  | cons k s =>
    have ha := (admissible_reverse _).mpr hs
    have hsum : HasSum (Hoffman.mzvTerm (k :: s).reverse)
        (Hoffman.mzv (k :: s).reverse) := ha.hasSum.summable.hasSum
    rw [multiZeta]
    apply HasSum.tsum_eq
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
    · rw [aux_eq, partialValue]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
    · change Tendsto (fun n => multiZeta.aux (k :: s) n) atTop _
      simp_rw [aux_eq]
      exact hsum.comp (tendsto_box _)

/-- Embedding the real span into ℂ preserves its rational dimension. -/
private lemma finrank_eq (n : ℕ) :
    Module.finrank ℚ (mzvSpanOfWeight n) = Module.finrank ℚ (Hoffman.mzvSpace ℚ n) := by
  let f := (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
  have hf : Function.Injective f := Complex.ofReal_injective
  rw [(Submodule.equivMapOfInjective f hf (mzvSpanOfWeight n)).finrank_eq]
  have he : f '' mzvSetOfWeight n =
      {z | ∃ s, Hoffman.Admissible s ∧ s.sum = n ∧ (Hoffman.mzv s : ℂ) = z} := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, ⟨ha, hw⟩, rfl⟩, rfl⟩
      exact ⟨s.reverse, (admissible_reverse s).mpr ha, by simpa [weight] using hw,
        congrArg Complex.ofReal (multiZeta_eq ha).symm⟩
    · rintro ⟨s, ha, hw, rfl⟩
      have h : AdmissibleIndex s.reverse := (admissible_reverse _).mp (by simpa)
      refine ⟨multiZeta s.reverse, ⟨s.reverse, ⟨h, by simpa [weight]⟩, rfl⟩, ?_⟩
      rw [multiZeta_eq h, List.reverse_reverse]
      rfl
  rw [mzvSpanOfWeight, Submodule.map_span, he]
  rfl

open PowerSeries in
private lemma coeff_eq (n : ℕ) :
    coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) = (zagierDim n : ℚ) := by
  let P := (1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹
  have hp : (1 - X ^ 2 - X ^ 3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h (m : ℕ) := congrArg (coeff m) hp
  simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one] at h
  change coeff n P = _
  have h0 : coeff 0 P = 1 := by simpa using h 0
  induction n using zagierDim.induct with
  | case1 => simpa [zagierDim] using h0
  | case2 => simpa [zagierDim] using h 1
  | case3 => simpa [zagierDim, h0, sub_eq_zero] using h 2
  | case4 n ih1 ih2 =>
    have hn := h (n + 3)
    rw [zagierDim, Nat.cast_add, ← ih1, ← ih2]
    simp [show 2 ≤ n + 3 by omega] at hn
    linarith

/--
**Zagier's conjecture**

The $\mathbb{Q}$-dimension of the vector space spanned by all multiple zeta values
of weight $n$ equals $d_n$, where $d_n$ is the Zagier dimension sequence
satisfying $d_0 = 1$, $d_1 = 0$, $d_2 = 1$, and $d_n = d_{n-2} + d_{n-3}$ for $n \geq 3$.
-/
theorem zagier_conjecture :
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n := by
  intro n
  rw [finrank_eq]
  exact_mod_cast ((Hoffman.hoffman_basis.1.2.2 n).2.trans (coeff_eq n))

end OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV
