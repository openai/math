module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteRegime
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-! # Two supply lemmas to help deployment at the Trace locus -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {s : Siting W}

lemma Arena.ci {I : Type} {z : Union.Foyer s.P I}
    (a : Arena s z) : z.U.CI := by
  obtain ⟨_,h⟩ := a.act.under.nonempty
  exact (a.act.under.valid.tempo _ h).ci

variable [Serre.Available.{0}]
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  {D : Daylight S} {r : Reservoir} {G₀ : Face} {K : Set S.clock.Color}
  {ι : Type} {Q : (s.g.shape s.g.base).Center}
  {t : ι → Locker.Request Q} {v : ι → S.FanMap}

/-- For any prescription we can stock and issue. -/
lemma OperaAt.issue (a : OperaAt D r s G₀ K)
    (valid : ∀ i, (t i).Valid)
    (disjoint : Pairwise fun i j => Disjoint ((v i).coin s.P.l) ((v j).coin s.P.l)) :
    ∃ p : ∀ i, (t i).Package, ∃ Y o, Sheet D r s G₀ K p Y v o := by
  choose p Y h using fun i => a.armoire.salon _ (valid i)
  choose o can using fun i => a.fresh _ _ _ (h i).1 (v i)
  exact ⟨p,Y,o,fun i => ⟨valid i, (h i).1, (h i).2⟩, can, disjoint⟩

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
