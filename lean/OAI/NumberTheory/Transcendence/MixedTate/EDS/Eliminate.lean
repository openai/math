module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.More
public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Shuffle
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Elimination and gap coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

variable {k : Type*} [CommRing k]
local notation "a" => X k false
local notation "b" => X k true

/-- Read coefficients only on the spellings; throw away words ending in A. -/
def gaps : T k Bool →ₗ[k] T k ℕ :=
  equiv.symm.toLinearMap.comp ((Finsupp.lcomapDomain spell spell_injective).comp equiv.toLinearMap)

@[simp] lemma coeff_gaps (P : T k Bool) (w) : gaps P w = P (spell w) := rfl

@[simp] lemma gaps_one : gaps (1 : T k Bool) = 1 := by ext; simp

def raise : T k ℕ →ₗ[k] T k ℕ :=
  casesHead 0 fun i => LinearMap.mulLeft _ (X k (i+1))

@[simp] lemma raise_left (i : ℕ) (P : T k ℕ) :
    raise (X k i * P) = X k (i+1) * P :=
  casesHead_left ..

@[simp] lemma raise_one : raise (1 : T k ℕ) = 0 := casesHead_one ..

lemma coeff_raise (P : T k ℕ) (w) :
    raise P w = match w with
    | [] | 0 :: _ => 0
    | (i+1)::v => P (i::v) := by
  rcases w with _ | ⟨(_|i),v⟩ <;> induction P using induct_left <;> simp [*]

lemma gaps_A (P : T k Bool) : gaps (A * P) = raise (gaps P) := by
  ext w
  rcases w with _ | ⟨(_|i),v⟩ <;> simp [coeff_raise, List.replicate_succ]

lemma gaps_B (P : T k Bool) : gaps (B * P) = X k 0 * gaps P := by
  ext w
  rcases w with _ | ⟨(_|i),v⟩ <;> simp [List.replicate_succ]

/-! ## Elimination -/

def adB : ℕ → T k Bool
  | 0 => B
  | i+1 => ⁅a, adB i⁆

def elim : T k ℕ →ₐ[k] T k Bool :=
  subLetters adB

@[simp] lemma elim_X (i : ℕ) : elim (X k i) = adB i :=
  subLetters_X ..

lemma adB_lie (i) : IsLie (adB i : T k Bool) := by
  induction i with
  | zero => exact .letter _
  | succ _ ih => exact ih.ad _

lemma elim_deriv {P : T k ℕ} (h : IsLie P) :
    ∃ Q, IsLie Q ∧ elim Q = ⁅a, elim P⁆ := by
  induction h with
  | zero => exact ⟨0, .zero, by simp⟩
  | letter i => exact ⟨_, .letter (i+1), by simp [adB]⟩
  | add _ _ i j =>
    obtain ⟨_,g,e⟩ := i
    obtain ⟨_,h,f⟩ := j
    exact ⟨_, g.add h, by simp [e,f]⟩
  | smul c _ i =>
    obtain ⟨_,g,e⟩ := i
    exact ⟨_, g.smul c, by simp [e]⟩
  | ad i h ih =>
    obtain ⟨_,g,e⟩ := ih
    refine ⟨_, (h.ad (i+1)).add (g.ad i), ?_⟩
    rw [map_add, map_bracket, map_bracket, e, map_bracket, elim_X, elim_X, adB]
    exact (leibniz_lie ..).symm

lemma elimination {P : T k Bool} (h : IsLie P) :
    ∃ Q, IsLie Q ∧ elim Q + P [false] • a = P := by
  induction h with
  | zero => exact ⟨0, .zero, by simp⟩
  | letter i =>
    cases i
    · exact ⟨0, .zero, by simp⟩
    · exact ⟨_, .letter 0, by simp [adB]⟩
  | add _ _ i j =>
    obtain ⟨_,g,e⟩ := i
    obtain ⟨_,h,f⟩ := j
    exact ⟨_, g.add h, by rw [map_add, coeff_add, add_smul, add_add_add_comm, e, f]⟩
  | smul c _ i =>
    obtain ⟨_,g,e⟩ := i
    exact ⟨_, g.smul c, by rw [map_smul, coeff_smul, mul_smul, ← smul_add, e]⟩
  | @ad i P h ih =>
    obtain ⟨Q,g,e⟩ := ih
    simp only [← List.replicate_one, coeff_ad_replicate, zero_smul, add_zero]
    rw [← e, lie_add, bracket_smul]
    cases i
    · simpa using elim_deriv g
    · exact ⟨_, (g.ad 0).add (((IsLie.letter 1).neg).smul (P [false])),
        by rw [map_add, map_bracket, map_smul, map_neg, elim_X, elim_X];
           simp only [adB, B, lie_skew]⟩

lemma IsLie.eliminate {P : T k Bool} (h : IsLie P) (ha : P [false] = 0) :
    ∃ Q, IsLie Q ∧ elim Q = P := by
  simpa [ha] using elimination h

/-! ## Evaluation -/

/-- Path of vertices ending at 0 with specified increments (the final 0
is not recorded). -/
def path : List k → List k
  | [] => []
  | x::u => (x + u.sum) :: path u

@[simp] lemma length_path (u : List k) : (path u).length = u.length := by
  induction u <;> simp [path, *]

abbrev power (x : k) (i : ℕ) := x ^ i

lemma raise_path (P : T k ℕ) (u : List k) :
    test power (path u) (raise P) = u.sum * test power (path u) P := by
  induction P using induct_left with
  | one => cases u <;> simp [path]
  | letter => cases u <;> simp [path, power, pow_succ', mul_assoc]
  | _ => simp [*, mul_add, mul_left_comm]

lemma path_adB (i : ℕ) (P : T k Bool) (x u) :
    test power (path (x::u)) (gaps (adB i * P)) =
      x ^ i * test power (path u) (gaps P) := by
  induction i generalizing P with
  | zero => simp [adB, gaps_B, path, power]
  | succ i ih =>
    rw [adB, Ring.lie_def, sub_mul, mul_assoc, mul_assoc,
      map_sub, gaps_A, map_sub, raise_path, ih, ih, gaps_A, raise_path, List.sum_cons]
    rw [pow_succ', mul_assoc, add_mul, mul_left_comm (x ^ i) u.sum, add_sub_cancel_right]

lemma path_elim (P : T k ℕ) (u) :
    test power (path u) (gaps (elim P)) = test power u P := by
  induction P using induct_left generalizing u with
  | one => cases u <;> simp [path]
  | letter i P ih =>
    rw [map_mul, elim_X]
    cases u
    · simp [path, (adB_lie i).nil]
    · rw [path_adB, ih, test_left]
  | _ => simp [*]

lemma path_shuffle {P : T k ℕ} (h : IsLie P) {u v : List k} (hu : u ≠ []) (hv : v ≠ []) :
    shuffleSum (fun w => test power (path w) (gaps (elim P))) u v = 0 := by
  simp only [path_elim]
  exact h.shuffle_test _ hu hv

lemma gap_poly (v : List k) (P : T k ℕ) :
    ∃ f : Polynomial k,
      (∀ x, f.eval x = test power (x::v) P) ∧ ∀ i, f.coeff i = test power v (res i P) := by
  induction P using induct_left with
  | one => exact ⟨0, by simp, by simp⟩
  | letter i P =>
    refine ⟨Polynomial.monomial i (test power v P), ?_, ?_⟩
    · simp [power, mul_comm]
    · intro j
      by_cases e : i = j <;> simp [Polynomial.coeff_monomial, e]
  | add _ _ i j =>
    obtain ⟨f,_,_⟩ := i
    obtain ⟨g,_,_⟩ := j
    exact ⟨f+g, by simp [*], by simp [*]⟩
  | smul c _ i =>
    obtain ⟨f,_,_⟩ := i
    exact ⟨Polynomial.C c * f, by simp [*], by simp [*]⟩

variable [IsDomain k] [Infinite k]

lemma power_ext {P : T k ℕ} (h : ∀ v, test power v P = 0) :
    P = 0 := by
  induction P using residual_induction with
  | zero => rfl
  | step P ih =>
    have hz (i) : res i P = 0 := by
      apply ih
      intro v
      obtain ⟨f,F,F'⟩ := gap_poly v P
      have : f = 0 := Polynomial.funext (by simp [F,h])
      rw [← F', this, Polynomial.coeff_zero]
    ext w
    cases w
    · simpa using h []
    · rw [← coeff_res, hz]; rfl

lemma gap_zero {P : T k ℕ} (h : gaps (elim P) = 0) :
    P = 0 :=
  power_ext (fun _ => by rw [← path_elim, h, map_zero])

lemma elim_zero {P : T k ℕ} (h : elim P = 0) : P = 0 :=
  gap_zero (by rw [h, map_zero])

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
