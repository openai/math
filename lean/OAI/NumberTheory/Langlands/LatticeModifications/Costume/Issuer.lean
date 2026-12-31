module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Smith

/-!
# Issuer at a costume
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open ArithmeticShtukas
open Supply

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable (x : Costume E S) (a : S.Record)

def issuer : Cart.Smith (B := x.B) (x.gear a) where
  aux r := x.wire (E.aux r)
  coin _ := x.issue a (E.src _)

lemma issuer_mint (A : Tokens) (e : E.On) (h : A.Plain) :
    x.mint a A ((x.issuer a).coin A) :=
  ⟨h, _, e.rotor _, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Costume
