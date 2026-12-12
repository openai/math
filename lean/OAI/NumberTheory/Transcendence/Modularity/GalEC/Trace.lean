module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Base
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Auxiliary elliptic trace coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open IsLocalRing

variable {q : Nat.Primes}

/-- Trace of a model with good reduction. -/
def modelTrace (M : EC ℤ_[q]) : ℤ :=
  (q : ℕ) + 1 - Nat.card (M.map (residue ℤ_[q])).Pt

/-- Good model from naively reading the given Weierstrass equation. -/
def Gives (M : EC ℤ_[q]) (E : EC ℚ) : Prop :=
  M.map (algebraMap ℤ_[q] ℚ_[q]) = E.map (algebraMap ℚ ℚ_[q])

open Classical in
/-- Trace of reduction; for all but finitely many q. We set this to zero
at primes where the given equation is not an integral good model. -/
def a (E : EC ℚ) (q : Nat.Primes) : ℤ :=
  if h : ∃ M : EC ℤ_[q], M.Gives E then h.choose.modelTrace else 0

lemma Gives.unique {E : EC ℚ} {M M' : EC ℤ_[q]} (h : M.Gives E) (h' : M'.Gives E) :
    M = M' := map_injective (FaithfulSMul.algebraMap_injective ..) (h.trans h'.symm)

lemma Gives.a_eq {E : EC ℚ} {M : EC ℤ_[q]} (h : M.Gives E) :
    E.a q = M.modelTrace := by
  have hM : ∃ M : EC ℤ_[q], M.Gives E := ⟨M,h⟩
  rw [a, dite_eq_left hM, hM.choose_spec.unique h]

end OAI.NumberTheory.Transcendence.Modularity.EC
