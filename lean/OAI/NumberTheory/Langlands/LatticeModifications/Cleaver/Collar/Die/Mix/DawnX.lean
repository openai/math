module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Beryl
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Sunrise
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Bear
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Spoke.Push
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Protocol

/-! # Sunrise over the X-test (T lane) -/

public noncomputable section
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

namespace Mix
variable {d : D.Die t} {w : D.Gears b n} {u : h.Hull Z}
variable (k : d.Mix w u)


open Deposit Slide Twins Shuttle
-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable (a : w.py.deck.Line) (g : Twins.High d.kiosk w.py.deck d.margin a)

abbrev stripe (s) := (column D.left a g).obj s

private lemma take_x {s z} (e : h.Edge s z) :
    ∃ r : h.hedgeX.grove.edge (k.pegX (stripe a g s)).1 (k.pegX (stripe a g z)).1,
      r.shoot = Freight.haul (t.wy (w.py.bare.f.obj a)) e.shoot ∧
      (k.oldX a).src.map (catchEdge _ _ e) ≫ (k.fx (stripe a g z)).hom =
        (k.fx (stripe a g s)).hom ≫ Stand.mapGrain _ _ _ _ _ _ r :=
  k.voucher.moveX (k.yHot (g s)) e

private lemma zero_x (s z) :
    (k.oldX a).src.map (0 : s ⟶ z) = 0 := by
  change (u.T _).src.h.map (h.run.map (0 : s ⟶ z)) = 0
  simp

variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw]

theorem open_x : k.pair.Open a g where
  admits := choice_admits k.xCharge.ok a g
  add := k.xHub.spoke.pref_add a g


variable [MintLaw] [BUP.Law] [ResinLaw]

def sunriseX (t₁ : sight k.wallX) :
    Sunrise k.glideX t₁ k.xEye (surge D.dx.metal) t.Ω (k.oldX a)
      (k.pair.atColumn a g) where
  peg s := k.pegX (stripe a g s)
  f s := k.fx (stripe a g s)
  k _ := Iso.refl _
  rays s := k.raysX (stripe a g s) t₁
  via {s z} f := by
    rcases k.xCharge.hinge.split f with rfl | ⟨e,rfl⟩
    · exact .inl ⟨k.zero_x a s z,
        k.xHub.spoke.pref_zero ((column D.left a g).map _) rfl⟩
    obtain ⟨edge,m,eq⟩ := k.take_x a g e
    exact .inr (D.dx.horizontal _ (k.fx (stripe a g s)) (k.fx (stripe a g z)) _ edge eq
      (k.xHub.spoke.pref_static a g e edge m))

end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
