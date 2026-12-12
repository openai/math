module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Implementation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Identity implementation estimate, both forms (*Arithmetic estimates* E.4)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit]

def identityBound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Arena} {t : Therm} (x : StateSpace A t ι) (K : ℝ) (b : Bond) (n : ℕ) : Prop :=
  (∀ p, Implements K 1 p →
    dist (run p (x.rho n)) (x.rho n) ≤ b.fee n) ∧
  (∀ (Y : Type) [Alphabet Y] (p : Y → Perm (box ι n)),
    (∀ y, Implements K 1 (p y)) →
    let v := A.anchor Y t.u ⊠ x.rho n
    dist (run (byKey p) v) v ≤ b.fee n)

structure IdentityResults (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  uniform (w K : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm), t.width ≤ w →
      ∀ S (x : StateSpace A t ι), x.Close a S → ∀ n, b.Ready S n → identityBound x K b n
  individual (K : ℝ) (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm)
      (x : StateSpace A t ι) : x.Localized → ∃ b, ∀ n, identityBound x K b n

def IdentityClaim : Prop :=
  ∀ [Digit] (ι : Type) [Fintype ι] [DecidableEq ι], IdentityResults ι

end OAI.NumberTheory.Transcendence.PeriodBounds
