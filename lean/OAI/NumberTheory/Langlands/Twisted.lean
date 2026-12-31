module

public import OAI.NumberTheory.Langlands.PNT.Twisted
public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights

/-!
Sharp prime law of P7 Z:dyadic, in a form for reuse (including thm:D).
Note `HasWeight` uses geometric Frobenius; `w` below is the
**arithmetic** weight.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

namespace FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))

/-- Multiplicity of the Tate line of arithmetic weight `w` as a subrepresentation. -/
def tateMult (w : ℤ) : ℕ :=
  if 2 ∣ w then Module.finrank (QpBar p) ((tateLine F p (w/2)).Hom X) else 0

end FRep

namespace WeightMonodromy

open PNT

class TwistedPrimeTheorem [PeriodRings] : Prop where
  geo {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      (ι : QpBar p ≃+* ℂ) (w : ℤ) {X : FRep (QpBar p) (AbsGal F)}
      (hg : X.Geometric) (hs : X.Semisimple) (hw : X.HasWeight ι (-w)) :
    HasTwistedPrimeLaw (ideals F)
      (fun v => ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v)) (X.tateMult w)

end WeightMonodromy

end

end OAI.NumberTheory.Langlands
