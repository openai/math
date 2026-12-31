module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Circus
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-! # Chamber clearance for cutting -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

variable (d : D.Die t)
variable (q : Duo D.left D.right v)

abbrev span (a : Bracket D.left D.right) :=
  a.left.width + a.right.width

/-- Clearance at every bracket in the margin. -/
structure Press (R : ℚ) : Prop where
  margin : d.margin = (q.C + 1) * R
  window : d.aperture ∈ Rees.Window R
  roll : ∃ P L, d.kiosk.Enrolled q P L d.B
  face : v.wharf.st.F = F ∪ G
  wealth : Wealth (x.machine m)
  glass : Cuisine.Quest.Glass U d.curtain
  paid (a) : Bracket.Open q R a →
    a.left.yaw = 0 → a.right.yaw = 0 →
    ∀ {y u c}, Cuisine.Swell (x.machine m) (m.station U (F ∪ G)) (span a) a.box y u c →
      d.Sale glass a
  shines (a) : Bracket.Open q R a → Gleams (d.cellar a) U a.box
  stockX : Fissure.Stock v.wharf.st (x.wide p m).lamp F.slots
  stockY : Fissure.Stock v.wharf.st (x.wide p m).lamp G.slots
  unaryX (a) : Bracket.Open q R a → a.right.yaw = 0 →
    ∀ k, Fissure.Sale v.wharf.st (span a) F.slots
      (d.cellar a k) (D.dx.office.duo.cut a.left.yaw k)
  unaryY (a) : Bracket.Open q R a → a.left.yaw = 0 →
    ∀ k, Fissure.Sale v.wharf.st (span a) G.slots
      (d.cellar a k) (D.dy.office.duo.cut a.right.yaw k)

end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
