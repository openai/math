module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Base

/-!
# Sequential dilution in song syntax

*Arithmetic estimates* §13 and *p-adic Schanuel* §8.
Take n+1 copies of a spectator register, with the first (leftmost)
being the one used in the baseline cable.
Re-use a pair of gates, with the remaining spectator slots idle,
and move the output of the first spectator slot to any desired slot.
Form a song taking the sequential mean of the n+1 midpoints.

Cf. `Shake` for a binary version at Seed level.
Related especially `PeriodBounds.Current.Tray` and `Grain`;
`part` as Register (including GHZ.Repeat.Train credits);
`seats` and `column` adapted from Register.
Different setting (through-index registers, not assuming the
centered geometry globally), and building actual scripts before
realization. Further credits as in `EvaluationDiagram`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit PeriodBounds Equiv
open scoped unitInterval

variable {ι : Type} {X A : Reg ι} {G : Reg ι → Type}

def part (n : ℕ) : I := ⟨((n:ℝ)+1)⁻¹, inv_nonneg.mpr (by positivity),
  inv_le_one_of_one_le₀ (by simp)⟩

/-- Recipe. Placements used rightmost (last index) first. -/
def stack : (n : ℕ) → Rope ι (Fin (n+1))
  | 0 => .leaf 0
  | n+1 => .seg (fun _ => part (n+1)) ((stack n).map Fin.succ) (.leaf 0)

@[implicit_reducible] def seats (A : Reg ι) : ℕ → Reg ι
  | 0 => A
  | n+1 => A.prod (seats A n)

/-- Exchange the first two seats. -/
def exchange (A : Reg ι) : (n : ℕ) → ∀ i, Perm (seats A (n+1) i)
  | 0, _ => prodComm _ _
  | _+1, _ => (prodAssoc ..).symm.trans
      ((prodCongr (prodComm ..) (Equiv.refl _)).trans (prodAssoc ..))

/-- Move the first to any seat. -/
def send (A : Reg ι) : (n : ℕ) → Fin (n+1) → ∀ i, Perm (seats A n i)
  | 0, _ => fun _ => Equiv.refl _
  | n+1, j => Fin.cases (fun _ => Equiv.refl _)
      (fun k i => (exchange A n i).trans (prodCongr (Equiv.refl _) (send A n k i))) j

def table (b : Cable (X.prod A)) :
    (n : ℕ) → Cable (X.prod (seats A n))
  | 0 => b
  | n+1 => (b.tensor (.O (seats A n))).perm (fun _ => prodAssoc ..)

/-- Placement from a script; then sequential dilution as a song. -/
def place (p : Script G (X.prod A)) :
    (n : ℕ) → Fin (n+1) → Script G (X.prod (seats A n))
  | 0, _ => p
  | n+1, j =>
      ((p.tensor (.ident (seats A n))).reindex (fun _ => prodAssoc ..)).seq
        (.perm fun i => prodCongr (Equiv.refl _) (send A (n+1) j i))

def dilutePair (p : Bool → Script G (X.prod A)) (n : ℕ) :
    EvaluationDiagram G (X.prod (seats A n)) :=
  (stack n).map fun j s => place (p s) n j

variable [OperatorBounds] {C : PriceSystem ι}

def column (y : Hall C (A.safe C.mood)) : (n : ℕ) → Hall C ((seats A n).safe C.mood)
  | 0 => y
  | n+1 => y ⊠ column y n

def occupy (y : Hall C (A.safe C.mood)) : (n : ℕ) → Fin (n+1) → Hall C ((seats A n).safe C.mood)
  | 0 => fun _ => y
  | n+1 => Fin.cases (y ⊠ hallO C ((seats A n).safe _))
      (fun j => hallO C (A.safe _) ⊠ occupy y n j)

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
