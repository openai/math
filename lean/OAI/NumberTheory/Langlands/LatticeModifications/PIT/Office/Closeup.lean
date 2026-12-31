module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Telescope
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# At a pair of paid apertures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open scoped Ac

namespace Office

variable {I D ι : Type} {M : Machine I}

/-- An MX acting by a given period. Condition at literal annual wire
cost, not in the quotient. -/
def Cleat.Forms {o : Office M D} (k : o.Cleat) (s : Station I) {p : Batch M.N}
    (f : MX M p p) : Prop :=
  ∀ᶠ i in s.U.f, o.map f i = (k.scalar i).app _

variable [Serre.Available.{0}]

def AtAperture (a b : Office M D) (s : Station I) (h : Heading D ι) (p : Sheet M.N D) : Prop :=
  Valuable s h p ∧ a.Rules s p ∧ b.Rules s p

/-- Comparison between two readings, including period cuffs at
given horizontal shots. -/
structure Closeup (a b : Office M D) (s : Station I) (h : Heading D ι) (r : ℝ) where
  F : AF (a.reader s.U).heart.C (b.reader s.U).heart.C
  scale : F.Scales r
  down (p : Sheet M.N D) : Mor ((b.reader s.U).obj p) (F ((a.reader s.U).obj p))
  first : b.Cleat
  excess : b.Cleat
  natural {p q} : a.AtAperture b s h p → a.AtAperture b s h q →
    ∀ f, (a.lease s).pass false p q f → (b.lease s).pass false p q f →
      down p ≫ₐ F.map ((a.reader s.U).map p q f) = (b.reader s.U).map p q f ≫ₐ down q
  cuffs {p} : a.AtAperture b s h p →
    ∀ f g, (b.lease s).pass false p p f → (b.lease s).pass false p p g →
    first.Forms s f → excess.Forms s g →
    Ac.CuffPair ((b.reader s.U).map p p f) (down p) ((b.reader s.U).map p p g)

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
