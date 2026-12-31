module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SampleMileage
public import OAI.NumberTheory.Langlands.LatticeModifications.MailCoach
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Locomotive
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Stagecoach
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock

/-!
# Mileage for scan via mail coach
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open DG Lab Supply Filter PIT

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable [BookLaw] [Price.InitialAPI] [SealLaw] [MoritaLaw] [CurtainLaw N] [DriveLaw N] [BareLaw]

theorem sampleMileage_of (seam : Condense N)
    (dense : ∀ [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
      {I L : Type} {H : L → Type} {S : Theme I}
      {U : UFrame I} {W : UFrame L} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m},
      x.Choir π p s F m → ∀ c,
        (x.scene U F m).Dense c ((x.clips π F m).forget F.plainHead.eff)) :
    SampleMileage N where
  scan {inst K _ I L H S U W Z x k π p s F m} h c q ci g t row e a := by
    let d := x.clips π F m
    have v : d.Valid :=
      ⟨fun _ => π.eventually_iff.symm.trans W.eventually_bind,
        .of_forall fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    change (x.stage U).Patron h.cart F m c e at a
    let o : d.flat.Open := a.open'.clear
    refine (dense g c).mail seam a.carnival.acoustic a.staffed a.carnival.toFestive
      (Clippings.base (o:=o) a.carnival.rides)
      ((BareLaw.valid K c).sampled g)
      (v.total _) (Depot.crowd_stock (bareLaw K c).toBasicLaw g.ci g.rows) t ?_
    filter_upwards [ci,g.rows,row] with i _ hi r
    obtain ⟨b,y⟩ := hi.warm (h.pull (π.piece i)) c
    change ((x.pull (π.piece i)).stage (Z i)).Patron _ _ _ _ b at y
    exact ⟨b,y.carnival.toFestive,r y,_,y.carnival.rides,
      Clippings.fold_gloss _ o y.open'.clear _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
