module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.NF
public import OAI.NumberTheory.Transcendence.Modularity.Galois

/-!
# Residual eigenpackets

Via the fixed identification `ιp`. The norm is normalized with |p|=1/p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)
open Filter

variable (p : Primes)

/-- p-adic absolute value on ℂ via `ιp`. -/
def pnorm : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue _).comp (ιp p).symm.toRingHom.injective

theorem pnorm_def (z : ℂ) : pnorm p z = ‖(ιp p).symm z‖ := rfl

def Integral (z : ℂ) : Prop :=
  pnorm p z ≤ 1

def Close (z w : ℂ) : Prop :=
  pnorm p (z - w) < 1

def Red (z : ℂ) (a : ZMod p) : Prop :=
  ∃ v : OBar p, ιp p v.val = z ∧ IsLocalRing.residue _ v = algebraMap _ _ a

variable {p}

def Entry.From (e : Entry) (q : Primes) (r : Res p) : Prop :=
  Red p (e.T q) (r.tr (FrobQ q)) ∧ Red p (e.S q) 1

/-- Good eigenvalues match `r` residually at almost all primes
(assuming cyclotomic determinant). -/
def Entry.Residual (e : Entry) (r : Res p) : Prop :=
  ∀ᶠ q in cofinite, e.From q r

end OAI.NumberTheory.Transcendence.Modularity
