module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Museum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CoreCase

/-! Discharging the pole-base hypotheses, matching CoreCase. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}


lemma galleries [S.Tidy] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChowModelAPI R.k] [Good (pt R.k)]
    [TrimOrientLaws R] [MarkProper R.p R.k R.n R.E] :
    Gallery S where
  loci := S.store.pqp
  closed a := by
    -- Same computation as in `Shape.store`
    have c : BProper (toPt (pi (fun i => (S.coreSub a i).space))) :=
      (BProper.pi_map (r := fun i => (S.coreSub a i).space.toPt)
        (fun _ => bounded.proper)).base (center_pb _)
    have d : BProper (S.cores a).toPt :=
      (c.base (prod.isPullback ..)).comp (TrimOrientLaws.aux S)
    have := d.rep.source
    exact d.uc

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
