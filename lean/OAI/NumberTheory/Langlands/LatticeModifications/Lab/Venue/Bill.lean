module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse

/-!
# A bill

Pullback of the terminal charges through a map into their book. Not
multiplied by any scale (useful for unnormalized charges).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {ι : Type} {L : Lab ι} {I : Type}
    (U : UFrame I) (V : I → Venue L)
    {A : Venue L}

/-- Unnormalized booking of fees. -/
def bill (F : A.C ⟶ (mix U V).C) (x : ∀ i, (V i).C.Obj → ℂ) :
    A.C.Obj → ℂ :=
  F.pull (pool U V x)

namespace Purse

variable {U V} {F : A.C ⟶ (mix U V).C} {x : ∀ i, (V i).C.Obj → ℂ}
    {z : ι → ℂ} {k r : ℝ}
    [Price.InitialAPI] [BookLaw]

lemma bill_through (h : Purse U V z x) (v : Crew U V) (hz : z ∈ L.ctube)
    (q : A.P.Quotes (mix U V).P F.h.obj z z r) :
    A.Through z (bill U V F x) :=
  (h.pool v hz).pull_quotes q

lemma bill_funds (h : Purse U V z x) (v : Crew U V) (hz : z ∈ L.ctube)
    (f : ∀ᶠ i in U.f, (V i).Funds z k (x i))
    (q : A.P.Quotes (mix U V).P F.h.obj z z r) :
    A.Funds z (k * r) (bill U V F x) :=
  (h.funds v hz f).pull_quotes q

end Purse
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
