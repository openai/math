module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MarketAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.ReportAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Pastry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Refresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.NoticeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.OrderAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Authentic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Consistent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MixingAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Shelter
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Mixing

import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ExtensionClosure
import OAI.NumberTheory.Langlands.AG.RoseProjective
import OAI.NumberTheory.Langlands.AG.Concrete.CArtClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.CutChargeClosure
import OAI.NumberTheory.Langlands.AG.EO.Scale
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.AG.Concrete.EngineClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HearthClosure
import OAI.NumberTheory.Langlands.AG.Dormant.SprayBuild
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Net.TowerClosure
import OAI.NumberTheory.Langlands.AG.CartierProof
import OAI.NumberTheory.Langlands.AG.Concrete.SleepClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TunnelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Dulling
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.EmptyK
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Mix
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Notice
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Scan
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Specimen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Orders
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet.Cash
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Serve

/-! # Minting closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Mint
open scoped AG.Concrete

local instance (G : Ground) : AG.ChowField G.k :=
  AG.chowField G.k G.p

attribute [local instance]
  AG.chartedAPI AG.extensionAPI AG.cartierAPI AG.stampAPI
  AG.Dormant.spray_api Node.emptyK Node.sampleAPI Node.dulling

@[scoped instance 100]
theorem carryAPI (G : Ground) : CarryAPI G := by
  have := eAPI G.k
  exact Mint.carryAPI G

@[scoped instance 100]
theorem projectAPI (G : Ground) : Node.ProjectAPI G.k := by
  exact Node.project_of G.p fun X => AG.EO.part_charge_frobG G.p X.closed

open AG in
theorem low_project (G : Ground) (j : ℕ) {X Y : Node G.k} {u : Y.Map X} {h : u.Strict}
    (a : EO.Calibrates u.map h) (x : X.K) :
    ∃ x' : X.K, EO.part j (EO.charge x') = EO.part j (EO.charge x) ∧
      u.pull (EO.charge x') = EO.part j (u.pull (EO.charge x)) ∧
      Node.Conveys j x x' := by
  rw [← Node.Map.pull_part]
  exact Node.low_project_of G.p (fun X => AG.EO.part_charge_frobG G.p X.closed) j a x

theorem detects_sheltered {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {A : Type} [Preorder A] {T : Node.Tower R.k A} (C : City S σ T)
    [C.Flourishes] (h : C.Sheltered) : C.Detects := by
  exact City.detects_scan h

theorem detects {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {A : Type} [Preorder A] {T : Node.Tower R.k A} (C : City S σ T)
    [C.Wealthy] : C.Detects := by
  exact detects_sheltered C City.sheltered_of

attribute [local instance] detects

@[scoped instance 100]
theorem orderAPI (R : Roster) : OrderAPI R := by
  constructor
  intro _ _ _ _ _ _ _ _ g
  exact City.honors_of g

@[scoped instance 100]
theorem marketAPI (R : Roster) : MarketAPI R := by
  constructor
  intro _ _ _ _ _ _ C _ t
  exact City.market_of t fun g => City.issuing_of t (C.honors g)

@[scoped instance 100]
theorem reportAPI (R : Roster) : ReportAPI R := by
  constructor
  intro _ _ _ _ _ _ C _ a i _ _ _ h
  exact City.Site.forecast (C := C) (i := ⟨a, i⟩) h

@[scoped instance 100]
theorem noticeAPI (R : Roster) : NoticeAPI R := by
  constructor
  intro _ _ _ _ _ _ _ _ _
  exact City.noticed_of

@[scoped instance 100]
theorem pastryAPI (R : Roster) : PastryAPI R := by
  constructor
  intro _ _ _ _ _ _ C _ _ rim b a i _ _ _ _ _ x y h
  have := b.ovens
  obtain ⟨j,f,p,g⟩ := City.serve (i := ⟨a,i⟩) rim b
    (fun X => AG.EO.part_charge_frobG R.p X.closed) City.Rivet.cash x y h
  exact ⟨_,j.2,f,p,g⟩

@[scoped instance 100]
theorem twinAPI (R : Roster) : TwinAPI R := by
  exact pastry_twin R

@[scoped instance 100]
theorem mixingAPI (R : Roster) : MixingAPI R := by
  constructor
  intro _ _ _ _ _ _ C _ _ rim
  exact City.mixing_of (fun X => AG.EO.part_charge_frobG R.p X.closed) rim

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
