module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Scan
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Aligned.Dispatch

/-!
# Horizontality from the sampling kit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

def ClippingCriterion : Prop :=
  ∀ [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
    {S : Theme I} {x : Years K S}
    {J : Type} {V : UFrame J} {H : J → Type} {Z : ∀ i, UFrame (H i)}
    {π : (V.bind Z).Reindex U} {p s F m},
    x.Choir π p s F m →
    (x.clips π F m).Valid ∧
    ∀ c, (x.scene U F m).Dense c ((x.clips π F m).forget F.plainHead.eff)

theorem horizontalOfClipping [SpanLaw] [DayLaw] [SealLaw] [Lab.BookLaw] [BareLaw]
    [Price.InitialAPI] [HallLaw] [CableKit] [Theme.GrowLaw]
    (clip : ClippingCriterion) :
    HorizontalLaw where
  shelf w c :=
    { passport := fun h => w.passport h c
      incl := fun a d => w.incl a d c
      gate := w.gate
      walk := fun a d i i' j j' le => w.walk a d i i' j j' le c
      echo := fun a d => ⟨(w.echo a d c).symm⟩
      scan := fun a d => ⟨(w.scanOfDense a d (clip a).1 ((clip a).2 c)).symm⟩
      send := fun a d => w.send a d c
      emit := fun v h a d => h.emit w v a d c
      dispatch := fun v h a d => h.dispatch w v a d c }

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
