module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks

/-! # The joint signature -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {a : S.QuakeShape} (M : Marks a)

abbrev Song (b : ℕ) := (x : M.Atom) → S.Call b x.1

variable {b : ℕ}
    {p : Nat.Primes} {l : S.Scope p}

/-- Payment at a plate (ordinary marks on this side), in physical units. -/
def Receives (D : ℕ) (s : M.Side) (X : l.Plate a s)
    (depth : ℝ) (sig : M.Song b) (c : M.Atom → ℝ) : Prop :=
  ∀ k w, S.Receipt D depth (X.frame w) (sig (M.usual s k w)) (c (M.usual s k w))

variable {M}

lemma Receives.mono {D} {s : M.Side} {X : l.Plate a s} {d d' sig c}
    (h : M.Receives (b := b) D s X d sig c) (hd : d' ≤ d) :
    M.Receives D s X d' sig c :=
  fun k w => (h k w).mono hd

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks
