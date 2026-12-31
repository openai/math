module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Cross
public import OAI.NumberTheory.Langlands.ActionA.Functor

/-! # Anchor guarantees with a second display -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    (q : F.Prompt L m A)

structure Track where
  play : Play q.Y.metal.C A
  coherent : play.Coherent
  factor (a) : q.Y.metal.price.Factor q.Y.metal.price (play.obj a).ob (q.c.rank a)
  lower : play.action.ModData q.c.action q.Y.H0

variable {q} {s : ActionA (F.V L m) A}
    (k : q.Cue s)

/-- Identifying an acted seed on its native meters. -/
structure Gesture (x : F.seeds.Obj) (a : A) where
  dest : F.thread
  via : Mor (q.c.F a) (q.c.F (q.c.via dest))
  iso : via.IsIso
  bank : q.c.vault.holds F.base via
  hop : IsoA (s (F.X L m x) a) (F.X L m (F.plus x dest))
  native (n h) :
    (q.Γ n).map hop.hom ≫ₐ q.row (F.plus x dest) n h =
      k.grow x n h a ≫ₐ q.c.active.wl _ via ≫ₐ q.c.F.map (q.step x dest n h).hom

namespace Roller

variable {T : Test ι} {i : Link q T}
    (r : Roller i) (x : F.seeds.Obj) (p : T.Packet)
    (h : r.live x p)
    (b : s.ModData q.c.action (See i p))

def grow (a : A) :
    Mor (See i p (s (F.X L m x) a)) (q.c.F (r.wire x p h ⊗ₒ a)) :=
  (b.move _ _).inv ≫ₐ q.c.action.map (r.rim x p h).hom (aid a) ≫ₐ (q.c.zip.zip _ _).hom

structure Anchor : Prop where
  align (n) (t : AT (q.Γ n) (See i p)) (a) : F.roll.live x n →
    q.c.action.map (t.app (F.X L m x)) (aid a) ≫ₐ (b.move _ _).hom =
      ((k.mod n).move _ _).hom ≫ₐ t.app _
  seat (t l) :
    (See i p).map (k.sit x t).hom ≫ₐ (r.rim (F.plus x t) p l).hom =
      r.grow x p h b (q.c.via t) ≫ₐ q.c.F.map (r.step x t p h l).hom
  glide {a d} {f : Mor (q.c.F a) (q.c.F d)} {u} :
    q.c.vault.holds F.base f → k.Sees x f u →
      (See i p).map u ≫ₐ r.grow x p h b d = r.grow x p h b a ≫ₐ q.c.active.wl _ f

end Roller

variable (z : Track q) (T : Test ι)

abbrev Track.line : Play (Hall q T) A :=
  z.play.post T.T.bar

@[implicit_reducible]
def follow {A C D E : Ac.{0}} [Tensor A]
    {s : ActionA C A} {t : ActionA D A} {u : ActionA E A}
    {i : AF C D} {j : AF D E}
    (a : s.ModData t i) (b : t.ModData u j) :
    s.ModData u (i.seq j) :=
  (a.promote.seq b.promote).toModData

def Track.listen (p) :
    (z.line T).action.ModData q.c.action (obs q T p) :=
  follow (z.play.tight_vert T.T.bar (T.gen.obj p)).modData z.lower

variable {T} (i : Link q T)

def Track.observing (θ : Follows (z.line T) i.rep s) (p) :
    s.ModData q.c.action (See i p) :=
  follow θ (z.listen T p)

variable {i}
    (r : Roller i) (e : Performance (F.venue L m).C A)

/-- The guaranteed comparison, for a chosen metal play. -/
def Pass (k : q.Cue e.action) : Prop :=
  ∃ θ : Follows (z.line T) i.rep e.action,
    Attested (z.line T) i.rep e θ ∧
    ∀ x p h, r.Anchor k x p h (z.observing i θ p)

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
