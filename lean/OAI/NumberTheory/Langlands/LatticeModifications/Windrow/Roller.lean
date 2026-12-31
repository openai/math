module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue
public import OAI.NumberTheory.Langlands.Price.Factor
public import OAI.NumberTheory.Langlands.LatticeModifications.Access

/-! # Rolling out in a second tester -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    (q : F.Prompt L m A)
    (T : Test ι)

abbrev Hall := T.Rep q.Y.metal.C
abbrev Link := (F.venue L m).C ⟶ Hall q T
@[implicit_reducible]
def evalP (p) := acFunctor (T.atPacket q.Y.metal.C p).h
@[implicit_reducible]
def obs (p) := (evalP q T p).seq q.Y.H0

variable {q T} (i : Link q T)

abbrev peek := acFunctor i.h

@[implicit_reducible]
def See (p : T.Packet) : AF (F.V L m) q.s.E :=
  (peek i).seq (obs q T p)

/-- Price prerequisite for enhanced extension. -/
def Rates : Prop :=
  ∃ P : Lab.Prices ι (Hall q T), L.Clear m P ∧ (F.scene L).Runs m P 1 i ∧
    ∀ {a} (g : Enh q.Y.metal.C q.Y.metal.C),
      q.Y.metal.price.Factor q.Y.metal.price g.ob a →
      ∀ ⦃z⦄, z ∈ L.tube → (P z).Factor (P z) (g.post T.T.bar).ob a

structure Roller where
  live : F.seeds.Obj → T.Packet → Prop
  wire : ∀ x p, live x p → A
  rim (x p h) : IsoA (See i p (F.X L m x)) (q.c.F (wire x p h))
  step (x t p h k) : IsoA (wire x p h ⊗ₒ q.c.via t) (wire (F.plus x t) p k)

namespace Roller
variable {i} (r : Roller i)

def ray (x) {p p' : T.Packet} (f : p ⟶ p') (h k) :
    Mor (q.c.F (r.wire x p h)) (q.c.F (r.wire x p' k)) :=
  (r.rim _ _ _).inv ≫ₐ q.Y.H0.map (((T.observe _).obj _).map f) ≫ₐ (r.rim _ _ _).hom

structure Raw : Prop where
  high (x) : ∀ᶠ p in T.high, r.live x p
  ok (x p) : r.live x p → q.Y.metal.ok (evalP q T p (peek i (F.X L m x)))
  plus (x t p) : r.live x p → r.live (F.plus x t) p
  spare (x) {p p' : T.Packet} (f : p ⟶ p') (h k) : q.c.vault.holds F.baseᶜ (r.ray x f h k)
  through (x t) {p p' : T.Packet} (f : p ⟶ p') (h k h' k') :
    q.c.active.wr (r.ray x f h k) (q.c.via t) ≫ₐ q.c.F.map (r.step x t _ k k').hom =
      q.c.F.map (r.step x t _ h h').hom ≫ₐ r.ray _ f h' k'

/-- Comparison from native packet m' into T packet p, ambient and actual. -/
structure Joint (m' p) where
  live (x) : r.live x p → F.roll.live x m'
  wire (x h) : IsoA (q.wire x m' (live x h)) (r.wire x p h)
  step (x t h k) :
    ((wire x h).hom ⊗ₐ aid _) ≫ₐ (r.step x t p h k).hom =
      (q.step x t m' (live x h)).hom ≫ₐ (wire _ k).hom
  cmp : AI (q.Γ m') (See i p)
  rim (x h) :
    (cmp.app _).hom ≫ₐ (r.rim x p h).hom =
      q.row x m' (live x h) ≫ₐ q.c.F.map (wire x h).hom

def Shared (p : T.Packet) : Prop :=
  ∃ m', Nonempty (r.Joint m' p)

def Detects : Prop :=
  ∀ (xs : List F.seeds.Obj) {x y} (f g : Mor (peek i (F.X L m x)) (peek i (F.X L m y))),
    (∀ p, r.Shared p → (∀ z ∈ xs, r.live z p) →
      (obs q T p).map f = (obs q T p).map g) → f = g

/-- Requirements on T, display, roller and anchoring. -/
structure Ready : Prop where
  resolves : T.Resolves
  rates : Rates i
  raw : r.Raw
  detects : r.Detects

end Roller

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
