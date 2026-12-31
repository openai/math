module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile

/-!
# Bank format for a summand

Only depends on static sizes (word independent). E.g. in main, bool lanes,
`false`=standard, `true`=dual. Auxiliary has just one block (dual).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

structure BankSpec where
  width : ℕ
  Wire : Type
  Lane : Type

namespace BankSpec

abbrev Bank (s : BankSpec) (R : Type) [CommRing R] :=
  s.Lane → Gauge s.width s.Wire R

abbrev shelf (s : BankSpec) (ι : Type) :=
  Shelf ι s.width s.Wire s.Lane

@[instance_reducible]
def summand (n : ℕ) (E : Type) {m : ℕ} (dim : Fin m → ℕ) : Option (Fin m) → BankSpec
  | none => ⟨n,E,Bool⟩
  | some i => ⟨dim i + 1, Unit, Unit⟩

variable (n : ℕ) (E : Type) {m : ℕ} (dim : Fin m → ℕ)

instance [Fintype E] : ∀ b, Fintype (summand n E dim b).Wire
  | none => inferInstanceAs (Fintype E)
  | some _ => inferInstanceAs (Fintype Unit)

instance [DecidableEq E] : ∀ b, DecidableEq (summand n E dim b).Wire
  | none => inferInstanceAs (DecidableEq E)
  | some _ => inferInstanceAs (DecidableEq Unit)

instance : ∀ b, Fintype (summand n E dim b).Lane
  | none => inferInstanceAs (Fintype Bool)
  | some _ => inferInstanceAs (Fintype Unit)

instance : ∀ b, DecidableEq (summand n E dim b).Lane
  | none => inferInstanceAs (DecidableEq Bool)
  | some _ => inferInstanceAs (DecidableEq Unit)

end BankSpec

abbrev Profile.spec {n : ℕ} {E : Type} (P : Profile n E) :
    Option P.Aux → BankSpec :=
  BankSpec.summand n E P.dim

end OAI.NumberTheory.Langlands.LatticeModifications
