module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Altitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Desc
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sailing
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Payee

/-- Payee-side assumptions (the Y scene). -/
structure Installed (g : Payee x U m Y) : Prop where
  canopy : ∃ vol rate, g.Canopy vol rate
  studio : ∃ b, g.studio.Valid g.head.cone b
  up : g.mode.up
  crew : ∃ c : Crew g.M g.D, c.Sound g.E True

variable (g : Payee x U m Y)
abbrev Metal := Mint g.studio.heart
abbrev Frame (A : g.Metal) := g.studio.Sightline g.head.cone g.mode A
abbrev see (A : g.Metal) := g.studio.seen g.head.cone g.mode A

end Payee

structure Contract (g : Payee x U m Y) (Z : Type) where
  wage : Wage U g.p Z
  fee : g.D → ℚ
  gate : Heading g.D g.ι
  mask : Z

variable {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Can test radially from the left and the net gap has a limit (at this wage). -/
def Radial {M : Machine I} {p : Lamps M} (w : Wage U p Z) (r : Wage.Rates Z) (v : Qty) (b : ℚ) : Prop :=
  (∀ᶠ t : ℚ in 𝓝[<] 1, w.pose (t • v) b) ∧
  ∀ z, Tendsto (fun t : ℚ => r.net (t • v) b z) (𝓝[<] 1) (𝓝 (r.net v b z))

namespace Contract

variable {g : Payee x U m Y} (c : Contract g Z) (k : Gear x U m Y) (a : g.Seed)

abbrev ok (q : g.Packet) := c.gate.live (g.width a q) (g.fee a q)
abbrev due (q : g.Packet) := c.fee (g.fee a q)
abbrev pose (q : g.Packet) := c.wage.pose (k.width g a q) (c.due a q)
abbrev reader (w : Watch g.M) := c.wage.reader g.v c.mask w c.fee
abbrev paid {q q' : g.Packet} (f : q ⟶ q') :=
  c.wage.Paid (k.width g a q) (c.due a q) (k.width g a q') (c.due a q') (k.tape g a f)

/-- The wage rates and corner condition. -/
structure Fund (r : Wage.Rates Z) : Prop where
  pays : Wage.Pays (m.station U k.face) c.wage r
  altitude : Altitude Y g.head (fun v d => c.gate.live v d → Radial c.wage r (k.watch.width v) (c.fee d))

/-- Validity conditions, for all seeds. -/
structure Valid : Prop where
  rates : ∃ r, c.Fund k r
  tail (a : g.Seed) : g.studio.test.Tail (c.ok a)
  live {a : g.Seed} {q} : c.ok a q → g.live a q
  pose {a : g.Seed} {q} : c.ok a q → c.pose k a q
  sailing : (c.reader k.watch).Sailing g.E c.gate g.t
  paid {a : g.Seed} {q q'} : c.ok a q → c.ok a q' → ∀ f : q ⟶ q', c.paid k a f

open Cache

/-- Contract row at a packet. -/
def row (q : g.Packet) : Row Z g.G where
  src := (c.wage.cropped (k.width g a q) (c.due a q) (k.joint g a q)).obj
  tgt := c.wage.earns c.mask (k.width g a q) (c.due a q) (k.joint g a q)
  cash := c.wage.cash c.mask (k.width g a q) (c.due a q) (k.joint g a q)

abbrev insert (q : g.Packet) : (c.row k a q).src ⟶ k.meal g a q :=
  (c.wage.cropped (k.width g a q) (c.due a q) (k.joint g a q)).insert

variable {A : g.Metal} (d : g.Frame A) (q : g.Packet)

abbrev link (h : g.live (k.load g a) q) :=
  (d.iso _ _ h).hom ≫ A.up.map (k.link g a q)

/-- Caller-specified seed arrow tracks source pocket insert through lens. -/
def Tracks {X} (f : X ⟶ g.gen.obj (k.load g a)) : Prop :=
  ∀ q, c.ok a q → ∀ h,
    ∃ i : (g.see A q).obj X ≅ A.up.obj (c.row k a q).src,
      i.hom ≫ A.up.map (c.insert k a q) = (g.see A q).map f ≫ link k a d q h

/-- Issued scene row realizes the contract row through lens. -/
def Reads (r : Row Z g.C.Obj) (f : r.src ⟶ g.gen.obj (k.load g a)) : Prop :=
  ∀ q, c.ok a q → ∀ h,
    ∃ i : r.map (g.see A q) ≅ (c.row k a q).map A.up,
      i.hom.src ≫ A.up.map (c.insert k a q) = (g.see A q).map f ≫ link k a d q h

/-- To check: in one good metal with a frame, seed arrow
tracks the contract insert. (Or all frame readings track.) -/
def Anchored {X} (f : X ⟶ g.gen.obj (k.load g a)) : Prop :=
  (∃ (B : g.Metal) (d : g.Frame B) (s : ℝ), B.Good s ∧ c.Tracks k a d f) ∨
  (∀ {B : g.Metal} {s : ℝ}, B.Good s → ∀ d : g.Frame B, c.Tracks k a d f)

def Issued (r : Row Z g.C.Obj) (f : r.src ⟶ g.gen.obj (k.load g a)) : Prop :=
  ∀ {B : g.Metal} {s}, B.Good s → ∀ d : g.Frame B, c.Reads k a d r f

def Issuable {X} (f : X ⟶ g.gen.obj (k.load g a)) : Prop :=
  ∃ T, ∃ cash : Z → (X ⟶ T), c.Issued k a ⟨X, T, cash⟩ f

end Contract
end Salaire

namespace Salaire

class Law : Prop where
  issue [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
    {g : Payee x U m Y} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {c : Contract g Z} {k : Gear x U m Y}
    {a : g.Seed} {X} {f : X ⟶ g.gen.obj (k.load g a)} :
    g.Installed → c.Valid k → c.Anchored k a f → c.Issuable k a f
  bare_pays [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {F : Face}
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {r : Recipe U (x.lamp m) Z} {wide fee vol} :
    Staffed x U m F →
    Recipe.Good (m.station U F) r wide fee →
    Worthy (m.station U F) (x.lamp m) vol →
    Wage.Pays (m.station U F) (r.wage wide) (Recipe.rates vol fee)

end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
