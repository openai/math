module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Gesture
import OAI.NumberTheory.Langlands.LatticeModifications.ClientCam
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # Positive lifting in a tester hall -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : PIT.Machine I}
    {F : PIT.Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable (q) (T : Test ι)

def Okay (p : T.Packet) (y : (Hall q T).triCat.ac) : Prop :=
  q.Y.metal.ok (evalP q T p y)

def beam {p p' : T.Packet} (f : p ⟶ p') (y) :
    Mor (evalP q T p y) (evalP q T p' y) :=
  ((T.observe _).obj y).map f

def wave {p p' : T.Packet} (f : p ⟶ p') (y) :
    Mor (obs q T p y) (obs q T p' y) :=
  q.Y.H0.map (beam q T f y)

variable {q} (z : Track q)

lemma Okay.act {p y} (h : Okay q T p y) (a) :
    Okay q T p ((z.line T).action y a) :=
  ⟨(z.factor a).high h.1,(z.factor a).low h.2⟩

lemma beam_act {p p' : T.Packet} (f : p ⟶ p') (y) (a) :
    beam q T f ((z.line T).action y a) = z.play.action.map (beam q T f y) (aid a) := by
  rewrite [Play.right_arrow]
  exact DGCat.Obj.comp_h_map (z.play.obj a) y (T.gen.map f)

lemma listen_move (p y a) :
    ((z.listen T p).move y a).hom = (z.lower.move (evalP q T p y) a).hom := by
  change _ ≫ₐ q.Y.H0.map (aid (z.play.action _ a)) = _
  rw [AF.map_aid,Mor.seq_aid]
  rfl

lemma on_wave {p p' : T.Packet} (f : p ⟶ p') (y) (a) :
    q.c.action.map (wave q T f y) (aid a) ≫ₐ ((z.listen T p').move y a).hom =
      ((z.listen T p).move y a).hom ≫ₐ wave q T f ((z.line T).action y a) := by
  unfold wave
  rw [listen_move,listen_move,beam_act]
  exact z.lower.natural (beam q T f y) (aid a)

variable {T} [RoofLaw] (r : T.Resolves)
    {x y : (Hall q T).triCat.ac}
    {live : T.Packet → Prop} (high : ∀ᶠ p in T.high, live p)
    (hx : ∀ p, live p → Okay q T p x)
    (hy : ∀ p, live p → Okay q T p y)
include r high hx hy

lemma tested {f g : Mor x y}
    (h : ∀ p, live p → (obs q T p).map f = (obs q T p).map g) : f = g :=
  (Test.clean (M := q.Y.metal) r).faithful (high.mono hx) (high.mono hy) f g
    (high.mono fun p hp => (q.ready.tails.ff (hx p hp) (hy p hp)).1 (h p hp))

lemma lift
    (f : ∀ p, live p → Mor (obs q T p x) (obs q T p y))
    (nat : ∀ {p p' : T.Packet} (u : p ⟶ p') (h k),
      wave q T u x ≫ₐ f _ k = f _ h ≫ₐ wave q T u y) :
    ∃ g : Mor x y, ∀ p h, (obs q T p).map g = f p h := by
  choose t ht using fun p h => (q.ready.tails.ff (hx p h) (hy p h)).2 (f p h)
  obtain ⟨g,e⟩ := (Test.clean (M := q.Y.metal) r).full live high hx hy t (by
    intro p p' u h k
    apply (q.ready.tails.ff (hx p h) (hy p' k)).1
    change q.Y.H0.map (beam q T u x ≫ₐ t _ k) = q.Y.H0.map (t _ h ≫ₐ beam q T u y)
    rw [AF.map_seq,AF.map_seq,ht,ht]
    exact nat u h k)
  exact ⟨g,fun p h => (congrArg q.Y.H0.map (e p h)).trans (ht p h)⟩

lemma liftIso
    (f : ∀ p, live p → IsoA (obs q T p x) (obs q T p y))
    (nat : ∀ {p p' : T.Packet} (u : p ⟶ p') (h k),
      wave q T u x ≫ₐ (f _ k).hom = (f _ h).hom ≫ₐ wave q T u y) :
    ∃ g : IsoA x y, ∀ p h, (obs q T p).map g.hom = (f p h).hom := by
  obtain ⟨a,e⟩ := lift r high hx hy (fun p h => (f p h).hom) nat
  obtain ⟨b,d⟩ := lift r high hy hx (fun p h => (f p h).inv) (by
    intro p p' u h k
    apply (f p h).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← nat u h k,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid,
      ← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq])
  exact ⟨⟨a,b,tested r high hx hx (fun p h => by
      rw [AF.map_seq,AF.map_aid,e p h,d p h,IsoA.hom_inv]),
    tested r high hy hy (fun p h => by rw [AF.map_seq,AF.map_aid,e p h,d p h,IsoA.inv_hom])⟩,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
