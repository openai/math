module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Step
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Color

/-!
# Following an issue across a foot

Proof of step lamp transfer.

Work with fixed tokens and tray for the foot in one year. Send the
incoming FG cut to predicate on the shot load. This construction, and
the morphism from the load to the atom, make sense on both sides
(even on years where trays don't match). Thus light on the second side
can be expressed ae as the push of that predicate.

The predicate follows through the junction by the cursor criterion,
the morphism through the lens by the billing formula; so the light
tints on the packet. Passing to votes gives the result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

namespace Sight
variable {W : WireSys B.N} (z : Sight s W) (T : Tray)

abbrev wc := (T.base z.A).withZoom T.badgeZoom
abbrev billSrc := g.costumer.currency T z.A ⊗ₒ z.X

def beam : Mor (z.shot.wire (z.billSrc T)) z.shot.atom :=
  (z.shot.wire.mul _ _).inv ≫ₐ (z.shot.x.billAt z.r T z.A ▷ₐ z.shot.aux) ≫ₐ
    (tBraid ..).hom

def expose : Mor (z.shot.load (z.billSrc T)) z.shot.tgt :=
  z.shot.eval.map (z.beam T) ≫ₐ
    z.shot.eval.map (bipro.incl (fun _ : z.shot.arg.idx => z.shot.atom) ())

def input (p : B.Cuts S W (z.wc T)) : Sb (z.shot.load (z.billSrc T)) :=
  (z.x.special z.v).sp
    (W.op.ten.cyl _ (W.op.ten.cyl (g.ribbon.v (z.wc T)) (W.toOp _ p)))

def image (p : B.Cuts S W (z.wc T)) : z.ray :=
  (z.expose T).push (z.input T p)

lemma expose_self : z.expose z.r.tray = z.shot.feed := by
  rw [expose, ← AF.map_seq, beam, Costume.billAt_self, Mor.seq_assoc, Mor.seq_assoc]
  rfl

lemma image_self (p : z.cut) : z.image z.r.tray p = z.speak p := by
  have i : z.input z.r.tray p = z.glare (z.seal p) := (z.seal_glare p).symm
  rw [image, expose_self, i]
  rfl

lemma image_heq (z' : Sight s W) (e : z = z') (t : T = z'.r.tray)
    {p : B.Cuts S W (z.wc T)} {q : z'.cut} (a : p ≍ q) :
    z.image T p ≍ z'.speak q := by
  subst z' T
  rw [eq_of_heq a]
  exact heq_of_eq (z.image_self q)
end Sight

abbrev Career.go (K : Career s U W) (A : Tokens) (X : B.N.op) (i : I) :
    Sight s (W i) := ⟨(K.studio i).x, (K.studio i).v, K.m i, A, X⟩

variable [Serre.Available.{0}] (K : Career s U W) (L : Career s V Y)

namespace Follow
variable {i : I} {u : UFrame J}
    (f : Foot (K.lot.rod i) u L.lot.rod)
    (A : Tokens) (X : B.N.op)
    {r : EraTour K L i}

abbrev spot : f.lens.Pkt Grade :=
  .single (f.atom ⟨deg A, X⟩)

variable (tick : Costume.Tour.Ticket (a := K.m i) (b := L.m) r f)

include tick
lemma beam (sub : A ⊆ (K.tray i).kit.tokens) (pl : A.Plain) :
    f.lens.Pas (f.src.cross ((K.go A X i).billSrc (K.tray i)))
      (f.grade.value ((spot K L f A X).term ()))
      ((K.go A X i).beam (K.tray i))
      (fun j => (L.go A X j).beam (K.tray i)) := by
  rw [Sight.beam, Costume.billAt_self (K.go A X i).shot.x (K.go A X i).r]
  exact (f.src.mul (g.costumer.currency (K.tray i) A) X).inv.seq
    (((tick.bill sub pl).wr (f.src.cross X)).seq (f.lens.braid ..))

lemma expose (sub : A ⊆ (K.tray i).kit.tokens) (pl : A.Plain) :
    (f.lens.clasp (f.src.cross ((K.go A X i).billSrc (K.tray i)))).Rel
      (Lens.Grade.clasp (M := K.lot.M) (i := i) (N := L.lot.M) f.grade (spot K L f A X))
      ((K.go A X i).expose (K.tray i))
      (fun j => (L.go A X j).expose (K.tray i)) :=
  (beam K L f A X tick sub pl).rel.clasp.seq
    (Lens.Grade.clasp_into (M := K.lot.M) (i := i) (N := L.lot.M) f.grade (spot K L f A X) ())

variable {k : (W i).Junction Y}
    (hv : k.Valid u) (cursor : EraCursor K L r k)
    {p : (K.go A X i).cut} {q} (h : k.rel p q)
include hv cursor h

lemma input :
    (f.lens.clasp (f.src.cross ((K.go A X i).billSrc (K.tray i)))).Tints
      ((K.go A X i).input (K.tray i) p)
      (fun j => (L.go A X j).input (K.tray i) (q j)) :=
  (tick.tracks_iff ..).mp (cursor.tracks (hv.op.cyl X
    (hv.op.cyl (g.ribbon.v (K.go A X i).w) (WireSys.Junction.op_rel.mpr h))))

lemma image (sub : A ⊆ (K.tray i).kit.tokens) (pl : A.Plain) :
    (Lens.Grade.clasp (M := K.lot.M) (i := i) (N := L.lot.M)
      f.grade (spot K L f A X)).Tints
      ((K.go A X i).image (K.tray i) p)
      (fun j => (L.go A X j).image (K.tray i) (q j)) :=
  (input K L f A X tick hv cursor h).push (expose K L f A X tick sub pl) f.lens.scales.exact

end Follow

lemma Step.tints {b : U.Branch V}
    {P : Projector K.lot L.lot b} {k : Tracks W Y}
    (h : Step K L P k) (w : P.Band)
    (t : Buoy I B.N.op) (vt : t.Valid K.lot)
    (p : (K.radio t).Cut) (q : (L.radio (t.reindex b.base)).Cut)
    (e : Flows b k p q) :
    (t.strip w).Tints ((K.radio t).play p) ((L.radio (t.reindex b.base)).play q) := by
  filter_upwards [h.via, h.valid, vt.focal.allowed.valid, vt.focal.plain, e, h.tray]
    with i hr hv sub pl lift tr hi
  obtain ⟨r, cur, tick⟩ := hr (w.good i hi)
  obtain ⟨z, hz, he⟩ := lift
  refine ⟨_, _, Follow.image K L (w.foot i hi) (t.bag i) (t.aux i) tick hv cur hz sub pl,
    heq_of_eq (Sight.image_self ..), ?_⟩
  filter_upwards [he, tr, b.back i] with j eq tr back
  exact Sight.image_heq (L.go (t.bag i) (t.aux i) j) (K.tray i)
    (L.radio (t.reindex b.base) j) (by rw [← back]; rfl) tr eq

theorem stepLamp (s : g.Shop) : StepLamp s := by
  constructor
  intro I J W Y U V K L b P k h _ _ t v v' p q e u
  exact ((h.tints K L u t v p q e).tint h.plugged).total v.holds
    (Table.push ((K.radio t).table U) v.holds _)
    (Table.push ((L.radio (t.reindex b.base)).table V) v'.holds _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
