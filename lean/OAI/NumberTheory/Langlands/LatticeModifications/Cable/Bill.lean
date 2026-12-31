module

public import OAI.NumberTheory.Langlands.LatticeModifications.SocketLat
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic

/-!
# Fees and bills for cables

A socket gives a ghost system for each wire, with its standard lattice.
Each pass charges a fee, the relative determinant (summed over wires),
positive on expansions. The bill of a cable normalizes the fee so it is
insensitive to rolling out through several turns. These notions are
intended for bounded passes, over perfect spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt
open scoped TensorProduct

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {D : ℕ}

namespace Pass

variable {a b : Socket p G n E} (v : Pass a b)

/-- Price contribution from one wire. -/
def post (e : E) : ℚ ⊗[ℤ] EPic G :=
  (v.rel e).relPic (a.std e)

/-- Aggregate fee of a pass. -/
def fee [Fintype E] : ℚ ⊗[ℤ] EPic G :=
  ∑ e, v.post e

end Pass

def bill [Fintype E] (c : Cable p G n E σ D) : ℚ ⊗[ℤ] EPic G :=
  ((p : ℚ)^D / (p^D - 1)) • c.pass.fee

end OAI.NumberTheory.Langlands.LatticeModifications.Cable
