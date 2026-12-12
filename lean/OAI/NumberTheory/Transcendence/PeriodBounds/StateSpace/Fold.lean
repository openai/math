module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Replica fold, *Arithmetic estimates* §E.3

Multibit fold starts at bit position j, inserting n new bits.
Peeling the last one by binary `Arena.refold` at position j,
then inserting the preceding n-1 bits also at j, places
all n bits contiguously in order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]

abbrev StateBlocks (n : ℕ) := Fin n → Bool

variable {X : Type}

def StateBlocks.peel (n : ℕ) : StateBlocks (n+1) ≃ Bool × StateBlocks n :=
  (Fin.snocEquiv (fun _ => Bool)).symm

def StateBlocks.peelPair (n : ℕ) :
    (StateBlocks (n+1) → X) ≃ ((StateBlocks n → X) × (StateBlocks n → X)) :=
  (Equiv.arrowCongr (peel n) (.refl X)).trans
    ((Equiv.curry ..).trans (Equiv.boolArrowEquivProd _))

def StateBlocks.peelZero : (StateBlocks 0 → X) ≃ X := Equiv.funUnique _ _

def Arena.pose (A : Arena) {Y : Type} (e : X ≃ Y) : A X ≃ A Y where
  toFun := run e
  invFun := run e.symm
  left_inv := run_inv (X := A.S) e
  right_inv := run_inv (X := A.S) e.symm

def Arena.foldMany (A : Arena) [A.Fold] (j : ℕ) :
    (n : ℕ) → A (StateBlocks n → X) ≃ A X
  | 0 => A.pose StateBlocks.peelZero
  | n+1 => (A.pose (StateBlocks.peelPair n)).trans <|
    (Arena.refold j).trans (Arena.foldMany A j n)

variable {A : Arena} [A.Fold] {t : Therm} {ι : Type}

def DigitBand.fold (B : DigitBand ι) (j n : ℕ) :
    A (Labels (B.pull (Prod.snd (α := StateBlocks n)))) ≃ A (Labels B) :=
  (A.pose (DigitBand.rows _).toEquiv).trans (A.foldMany (X := Labels B) j n)

variable [Finite ι]

def AmbientSpace.fold (j n : ℕ) (x : AmbientSpace A t (StateBlocks n × ι)) : AmbientSpace A t ι :=
  form _ (fun k => (radial k).fold j n (x.rep k))

def AmbientSpace.spread (j n : ℕ) (x : AmbientSpace A t ι) : AmbientSpace A t (StateBlocks n × ι) :=
  form _ (fun k => ((radial k).fold j n).symm (x.rep k))

def StateSpace.fold (j n : ℕ) (x : StateSpace A t (StateBlocks n × ι)) : StateSpace A t ι :=
  ofVal (AmbientSpace.fold j n x.val)

def StateSpace.spread (j n : ℕ) (x : StateSpace A t ι) : StateSpace A t (StateBlocks n × ι) :=
  ofVal (AmbientSpace.spread j n x.val)

end OAI.NumberTheory.Transcendence.PeriodBounds
