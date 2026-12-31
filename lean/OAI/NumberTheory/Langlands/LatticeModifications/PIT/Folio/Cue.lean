module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.SpoolIso
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Tinsel
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge

/-!
# The cues of the actor performance

A module action on the venue with precise seed formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open scoped Ac
open DG

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

section
variable (F : Folio M D ι)

abbrev room := Bench.Thread.rooms F.U M.bench
abbrev base : F.room.Region := F.U.cls F.hedge.region

abbrev plus (x : F.seeds.Obj) (a : F.thread) : F.seeds.Obj :=
  (F.hedge.attach x.1 a,x.2)

lemma live (x a p) : F.roll.live (F.plus x a) p ↔ F.roll.live x p := Iff.rfl

abbrev studio := F.bill.studio
abbrev scene (L) := F.bill.scene L

abbrev venue (L m) := (F.scene L).sec m
abbrev V (L m) := (F.venue L m).C.triCat.ac
abbrev gen (L m) := (F.scene L).gen m
abbrev X (L m) (x : F.seeds.Obj) : F.V L m := (F.gen L m).obj x

abbrev line (L m) {x y} (e : F.seeds.edge x y) : Mor (F.X L m x) (F.X L m y) :=
  (F.gen L m).map e

end

variable {F : Folio M D ι}

abbrev Open.carriage (o : F.Open) := o.clear.carriage F.eff


def Bound.rollout (b : F.Bound) (x a p) (h : F.roll.live x p) :
    IsoA (wire b x p h ⊗ₒ a) (wire b (F.plus x a) p h) :=
  Bench.Thread.iso _ _ fun i =>
    Rollout.step M i (F.stamp.batch i) (x.1.1.atom i) (a.1 i) (p.val.box i)

variable [Serre.Available.{0}] {s : F.Setting} {A : Ac.{0}} [Tensor A]

/-- Specify all the choices below the venue action. -/
structure Prompt (F : Folio M D ι) (L : Lab ι) (m : Seal.Mode) (A : Ac.{0}) [Tensor A] where
  s : F.Setting
  l : F.Liner s
  Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint (Heart.step F.U s.H)
  ready : (Studio.Gauge.mk l.view Y : F.studio.Gauge L m _).Ready
  c : s.Tinsel A

namespace Prompt
variable {L : Lab ι} {m : Seal.Mode} (q : F.Prompt L m A)

abbrev gauge : F.studio.Gauge L m (Heart.step F.U q.s.H) :=
  ⟨q.l.view,q.Y⟩

abbrev Γ := q.gauge.Γ

abbrev wire (x p) (h : F.roll.live x p) : A := q.c.via (q.l.wire x p h)

def row (x p) (h : F.roll.live x p) :
    Mor (q.Γ p (F.X L m x)) (q.c.F (q.wire x p h)) :=
  (q.ready.snap x p h).hom ≫ₐ q.l.row x p h ≫ₐ (q.c.tie _).hom

def step (x a p) (h : F.roll.live x p) :
    IsoA (q.wire x p h ⊗ₒ q.c.via a) (q.wire (F.plus x a) p h) :=
  q.c.render.pass a (q.l.bound.rollout x a p h)


structure Valid : Prop where
  op : F.Open
  liner : q.l.Tracks
  good : q.c.Good
  header : (∀ ⦃x y⦄ (f : Mor (q.c.F x) (q.c.F y)), q.c.vault.holds ⊤ f) ∨
    (∀ x p h, (q.l.row x p h).IsIso)

variable (e : ActionA (F.V L m) A)

/-- Output data for the cue, over a fixed action. -/
structure Cue where
  mod (p) : e.ModData q.c.action (q.Γ p)
  sit (x a) : IsoA (e (F.X L m x) (q.c.via a)) (F.X L m (F.plus x a))

namespace Cue

variable {q e} (b : q.Cue e)

/-- Seeing action on generators. -/
def grow (x p) (h : F.roll.live x p) (a : A) :
    Mor (q.Γ p (e (F.X L m x) a)) (q.c.F (q.wire x p h ⊗ₒ a)) :=
  ((b.mod p).move _ _).inv ≫ₐ
    q.c.action.map (q.row x p h) (aid a) ≫ₐ (q.c.zip.zip _ _).hom

/-- Ambient realization criterion for a static arrow at a seed. -/
def Sees (x) {a d} (f : Mor (q.c.F a) (q.c.F d))
    (u : Mor (e (F.X L m x) a) (e (F.X L m x) d)) :=
  ∀ p h,
    (q.Γ p).map u ≫ₐ b.grow x p h d =
      b.grow x p h a ≫ₐ q.c.active.wl _ f


/-- Primary output laws. -/
structure Plays : Prop extends q.Valid where
  maps (x) {a d} (f g : Mor a d) :
    q.c.F.map f = q.c.F.map g → e.map (aid x) f = e.map (aid x) g
  static (x) {a d} (f : Mor (q.c.F a) (q.c.F d)) :
    q.c.vault.holds F.base f → ∃ u, b.Sees x f u
  seat (x a p h) :
    (q.Γ p).map (b.sit x a).hom ≫ₐ q.row (F.plus x a) p h =
      b.grow x p h (q.c.via a) ≫ₐ q.c.F.map (q.step x a p h).hom
  detect {x y a d} (f g : Mor (e (F.X L m x) a) (e (F.X L m y) d)) :
    (∀ᶠ p in F.studio.test.high, (q.Γ p).map f = (q.Γ p).map g) → f = g

end Cue
end Prompt
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

