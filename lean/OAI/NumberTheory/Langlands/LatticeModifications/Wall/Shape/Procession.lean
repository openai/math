module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Parade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Tiara
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mass

/-!
# Prescribing the normal polynomial, with flexibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG AG.Space

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)] [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [TileOrientation R.p R.k R.n R.E] [WTProgram R] [ChartChow R.k]

/-- For any tiara and any normal polynomial agreeing on the marked center, we
can issue a Festival respecting exactly that polynomial, the corresponding `centerForm`
and the chosen seer.
-/
def Procession (S : Shape R) (r : Reservoir) : Prop :=
  ∀ (c : S.Center) (z : c.Quill) (s : c.Pavilion) (q : c.Ink),
    z.Fits s → s.Proper → c.Spec z q →
      Nonempty (c.Tiara z q) ∧
      ∀ (t : c.Tiara z q) (p : Regalia S.Panel),
        p.Homog z.m → p.Monic z.m →
        t.maker.train ((c.trim z).highC c.idx) = p.train ((c.trim z).highC c.idx) →
        ∃ j : c.Jamboree z s q,
          j.flare.Festival r ∧ j.maker = p ∧ j.seer = t.seer ∧ j.form = c.centerForm z p

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
