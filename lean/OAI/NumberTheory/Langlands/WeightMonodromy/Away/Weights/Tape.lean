module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Circuit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.Place.RatEquiv

/-!
# Galois incidence tapes

Interface to the geometry in the weight recurrence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Real Filter

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (R : Rows (AbsGal ℚ) K) (v : FinPlace ℚ)

def spool (a : ℕ) {n d : ℕ} {V : BandID n d → Type}
    (label : Sigma V → AbsGal ℚ) (i : Fin n) (x : ∀ j, V (i,j)) : Prop :=
  ∃ g ψ : AbsGal ℚ, IsConj v.aFrob ψ ∧
    ∀ j, R.Congr a (label (site x j)) (ψ^j.val * g)

def tick (ok : Nat.Primes → Prop) (a : ℕ) (g h : AbsGal ℚ) (q : Nat.Primes) : Prop :=
  ok q ∧ ∃ ψ, IsConj (FinPlace.ratEquiv.symm q).aFrob ψ ∧ R.Congr a g (ψ * h)

/-- Galois labels with vertical matching through Frobenius shifts and low discrepancy
graphs computing prime averages, also by Frobenius shifts. -/
def Tape (ok : Nat.Primes → Prop) (n d : ℕ) (ε δ T : ℝ) (a : ℕ)
    (req : Need) : Prop :=
  ∃ (C : Ac.{0}) (_ : Abel C) (_ : Measured C) (X : C)
    (V : BandID n d → Type) (_ : ∀ b, Fintype (V b))
    (chart : Chart X V) (label : Sigma V → AbsGal ℚ),
    req.Ok C ∧ len C X = 1 ∧ Vertical ε chart (spool R v a label) ∧
    Polls (log v.q) δ T chart fun x => tick R ok a (label x)

def Tapes (ok : Nat.Primes → Prop) : Prop :=
  ∀ (n d : ℕ), 2 ≤ n → ∀ ε δ r : ℝ, 0 < ε → 0 < δ → 0 < r →
    ∀ᶠ T in atTop, ∀ req, Tape R v ok n d ε δ T (precision r T) req

def TapeTheorem : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (R : Rows (AbsGal ℚ) K), R.rep.FinitelyRamified →
    ∀ (ok : Nat.Primes → Prop), (∀ᶠ q in cofinite, ok q) →
      ∀ v, R.rep.UnramifiedAt v → Tapes R v ok

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
