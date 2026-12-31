module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.PointLights
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel

/-!
# Actual horizontal tag

At Actual podia. Tag on any record. Take a physical ticket (generic cut
on a sigil word), dye and specialize in the viewing Armor. Widening it
shows the coin of the ticket (after width reduction).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual

open CategoryTheory.Langlands
open KH Supply
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable (m : Actual B p) (h : m.Polished)

/-- Ticket: specialize the dye in a narrow viewing Armor. -/
def ticket (g : Foundry B S) (v : Size) (u : Sigils) (x : m.outpost.Cuts S u) :
    Sb ((m.toPodium.armor.eye v).eval (m.toPodium.step g u)) :=
  ((m.issuer h).tailor.special v).sp (g.dye (W := m.outpost.sys) u x)

-- Variant of Issuer.widen_raw, bypasses the need to extend x to a plan.
lemma widen_ticket (g : Foundry B S) (v : Size) (u : Sigils) (x : m.outpost.Cuts S u) :
    m.toPodium.widen v (m.ticket h g v u x) =
    m.toPodium.coin v.property g u (genRed v x) := by
  let t := m.issuer h
  let X := B.wire S u
  let Y := (g.ribbon.v u).unop
  let p : t.sys.pred X := x
  have e : m.R.door.cut v.property (genRed v x) = ((t.issue v.property).sp p) :=
    (t.pair v.property p).cut
  refine (t.widen_special v (t.sys.ten.cyl Y p)).trans ?_
  rw [(t.issue v.property).sp_cyl]
  unfold Podium.coin
  rw [e]
  rfl

variable [VelocityKit.{0}]

/-- The actual tag (at a token word). -/
abbrev tag (s : g.Shop) (l : S.Scope p) : KH.Tag m.outpost (m.plate h s l) :=
  fun r e A => m.ticket h g (Cloud.normalize e) (wordAt r A)


lemma widen_tag (s : g.Shop) (l : S.Scope p) (r : (m.script S).Record)
    (e : ℝ) (A : Tokens) (x : m.outpost.Cuts S (wordAt r A)) :
    m.toPodium.widen (Cloud.normalize e)
        (X := m.toPodium.step g (wordAt r A)) (m.tag h s l r e A x) =
    m.toPodium.coin (Cloud.normalize e).property g (wordAt r A)
      (genRed (Cloud.normalize e) x) :=
  m.widen_ticket h g _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual
