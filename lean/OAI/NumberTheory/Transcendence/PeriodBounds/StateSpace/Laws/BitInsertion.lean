module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fold

/-!
# Elementary coherence of arbitrary bit insertions

Together with the action compatibility for exposing more bits, these
back reading actions on blocks and subsets within a prefix. Relations
are given as usual by the elementary squares (interchange for any two
slots). We include even the convention allowing scattered blocks in
the “late blocks” convergence statement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

namespace StateBlocks

variable {ι : Type}

def vacant : StateBlocks 0 × ι ≃ ι := Equiv.uniqueProd _ _

def single : Bool ≃ StateBlocks 1 := (Equiv.funUnique _ _).symm

def wirePeel {n : ℕ} (e : StateBlocks (n+1) ≃ Bool × StateBlocks n) :
    StateBlocks (n+1) × ι ≃ Bool × StateBlocks n × ι :=
  (e.prodCongr (.refl _)).trans (Equiv.prodAssoc ..)

def twin : ι ⊕ ι ≃ Bool × ι := (Equiv.boolProdEquivSum ι).symm

def exchange : Bool × Bool × ι ≃ Bool × Bool × ι where
  toFun w := (w.2.1,w.1,w.2.2)
  invFun w := (w.2.1,w.1,w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end StateBlocks
open StateBlocks

section
variable [Digit] {A : Arena} [A.Fold] {t : Therm} {ι : Type} [Finite ι]

def AmbientSpace.insertBit (j : ℕ) (x : AmbientSpace A t (Bool × ι)) : AmbientSpace A t ι :=
  fold j 1 (x.reindex (single.prodCongr (.refl _)))

def StateSpace.insertBit (j : ℕ) (x : StateSpace A t (Bool × ι)) : StateSpace A t ι :=
  fold j 1 (x.reindex (single.prodCongr (.refl _)))

def AmbientSpace.dups (x : AmbientSpace A t ι) := (x.tensor x).reindex twin

def AmbientSpace.blockPow (n : ℕ) (x : AmbientSpace A t ι) :=
  pile (fun _ : StateBlocks n => x)

/-- Insert bits from last to first; pos gives the slot at the moment of insertion. -/
def AmbientSpace.weave :
    (n : ℕ) → (Fin n → ℕ) → AmbientSpace A t (StateBlocks n × ι) → AmbientSpace A t ι
  | 0, _, x => x.reindex vacant
  | n+1, pos, x => weave n (Fin.init pos) (insertBit (pos (Fin.last n)) (x.reindex (wirePeel (peel n))))

end

namespace AmbientSpace

class BitInsertionLaws : Prop where
  fold_zero [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j : ℕ) (x : AmbientSpace A t (StateBlocks 0 × ι)) :
    x.fold j 0 = x.reindex vacant
  fold_peel [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (j n : ℕ) (x : AmbientSpace A t (StateBlocks (n+1) × ι)) :
    x.fold j (n+1) = fold j n (insertBit j (x.reindex (wirePeel (peel n))))
  insertBit_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ : Type} [Finite κ] (j : ℕ) (e : ι ≃ κ) (x : AmbientSpace A t (Bool × ι)) :
    (insertBit j x).reindex e = insertBit j (x.reindex ((Equiv.refl Bool).prodCongr e))
  insertBit_insertBit [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {i j : ℕ} (h : i ≤ j) (x : AmbientSpace A t (Bool × Bool × ι)) :
    insertBit i (insertBit j x) = insertBit (j+1) (insertBit i (x.reindex exchange))
  blockPow_zero [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : AmbientSpace A t ι) : (blockPow 0 x).reindex vacant = x
  blockPow_succ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (n : ℕ) (x : AmbientSpace A t ι) :
    (blockPow (n+1) x).reindex (wirePeel (peel n)) = dups (blockPow n x)
  reindex_id [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : AmbientSpace A t ι) : x.reindex (Equiv.refl _) = x
  reindex_comp [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {κ ν : Type} [Finite κ] [Finite ν] (e : ι ≃ κ) (d : κ ≃ ν) (x : AmbientSpace A t ι) :
    (x.reindex e).reindex d = x.reindex (e.trans d)
  late [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (n : ℕ) {x : AmbientSpace A t ι} (h : x ∈ ambient A t ι) :
    Tendsto (fun pos => weave n pos (blockPow n x)) atTop (𝓝 x)

end AmbientSpace

end OAI.NumberTheory.Transcendence.PeriodBounds
