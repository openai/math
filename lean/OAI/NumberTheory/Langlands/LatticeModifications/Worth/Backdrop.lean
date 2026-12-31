module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Ready.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Earnings
import OAI.NumberTheory.Langlands.LatticeModifications.Bound
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Ceil
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Screen
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Heat

/-! # Assembly in an activated setting -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Wall Campaign
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {K : LabelKit} {R : RateAtlas K}

theorem backdrop [Vent] [Roofs] [VentLaw] [HaveLayout] [HaveLandings]
    [RecitalLaw.{0,0,0}] [ActKit.{0}]
    (dim : 0 < S.clock.totalDim)
    {H : Fleet R p} {l : S.Scope p} {g : Sovereign}
    {T} (box : H.BoxLaw.{0} T) (bases : Bases H l) (vital : H.Vital.{0} l)
    (stock : Bay.Stock H l) (dispatch : Dispatch.Ready H l)
    (earn : g.Prosperous)
    (deals : ∀ {s : Spire l} {u : EaglePath s} {Ω : Mask S} {σ : Summit u Ω},
      g.accept σ → σ.Deals σ.Selected) :
    Service H l g where
  economy := by
    intro s u Ω σ k I M p h b y t P r D z paint allows accept turn savory screen
    obtain ⟨L,lim⟩ := screen.layout
    have ok := earn accept
    let st : Studio σ k P r D paint z :=
      ⟨bases,vital,ok.sound,ok.reads,deals accept,turn,screen,L,lim⟩
    have goods := stock.goods P
    refine ⟨goods.cone screen turn.valid,st.ceiling,goods.bite screen turn,
      dispatch.detector screen turn.valid savory st.stage,
      screen.bound bases,?_⟩
    intro U age pos
    obtain ⟨v,sel,dr⟩ := st.dribble U age pos
    exact ⟨st.heat dim box age pos,v,sel,sel.usable ok.revered k,dr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
