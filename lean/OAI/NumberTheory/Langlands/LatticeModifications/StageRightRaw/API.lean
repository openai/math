module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Rig
public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Strict
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.Chosen
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp.Quota
public import OAI.NumberTheory.Langlands.DG.Graph.Burgeon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding.RankVia
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.SpoolIso
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Annual.Entry

/-!
# Raw spectator operations on the strict expanded seed graph

For Stage Right. Let J be the eligible subgraph: all larger seed edges between
vertices with policy-approved words. Every thread has a literal attachment operation
on J. This gives a good rig with marks for every attachment; we compute the readings
of the attachment edges through the rig.

Cf. Paper 4, calibration:1192–1206.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw

open Filter DG PIT Supply Emission Enlarge Pair.Illum
open scoped Ac

section
variable [Serre.Available.{0}]

abbrev port {I : Type} (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) :
    Bonus.Port f.K (f.S.theme I) :=
  ⟨f.years I, U, F, m⟩

abbrev ReadyMark (f : Starlight) (e : Extension f.W) :=
  e.Marked f.regionSeed f.regionTest

/-- Input: a bare rank port, extension each year and corresponding step stock.
The policy serves both as the parameter of `strict` (sound frame required)
and for the quota restriction. Require marked years almost everywhere. -/
structure Case where
  I : Type
  f : Starlight
  U : UFrame I
  F : Face
  m : f.records I
  π : (I → Tokens) → Prop
  E : I → Extension f.W
  R : Stock.Step U (fun i => (E i).V) (fun i => (E i).scale f.scale)
  sound : (strict (port f U F m) π).Sound
  marked : ∀ᶠ i in U.f, ReadyMark f (E i)

namespace Case

variable (c : Case)

abbrev P := port c.f c.U c.F c.m
abbrev frame := strict c.P c.π
abbrev boosts : Boosts c.P := fun i => (c.E i).boost
abbrev easel := c.frame.easel c.boosts
abbrev quota (x : c.P.V) := c.π x.val.w
abbrev stamp := (strictBore c.P c.π c.boosts).quota c.quota
abbrev J := c.stamp.seed.onVertices c.quota
abbrev j := c.stamp.seed.onMap c.quota

abbrev plan := c.U.ranked fun _ => c.f.H
abbrev store := c.U.store fun i => (c.E i).T
abbrev site (i) := (c.E i).seed c.f.regionSeed
abbrev bank : c.store.Region := c.U.cls c.site
abbrev thread := c.P.H.thread
abbrev via := (c.f.binding c.I).via c.U (fun _ => c.f.scale)

/-! ### The exact rig and comparison -/

abbrev live (x : c.J.Obj) := c.frame.live x.val

lemma ok (x : c.J.Obj) (p) (h : c.live x p) :
    c.frame.gesso.plan.ok (c.frame.obj x.val p) :=
  c.sound.bounded _ _ h

abbrev w (x : c.J.Obj) (p : c.frame.book.Packet) (i : c.I) :=
  Rollout.w c.P.M i (c.P.bill.stamp.batch i) (x.val.val.atom i) (p.val.box i)

/-- Raw wire thread, before or after expansion. -/
abbrev raw (x : c.J.Obj) (p) (h : c.live x p) : c.thread :=
  ⟨c.w x p, by
    obtain ⟨b, hb⟩ := c.ok x p h
    let := c.f.tight.sound_contract
    refine ⟨b, hb.mono fun i hi => ?_⟩
    exact ((c.f.W.pull _).len_eq _).ge.trans hi⟩

abbrev wire (x : c.J.Obj) (p) (h : c.live x p) := c.via (c.raw x p h)

/-- Put old seed reading on the explicit wire (in the old realization). -/
abbrev oldRim (x : c.J.Obj) (p) (h : c.live x p) :=
  c.frame.gesso.plan.totalIso _ (c.ok x p h)

@[implicit_reducible]
def rig : StageRight.Rig (U := c.stamp.studio) c.R.stock c.j where
  bank := c.bank
  view := .id _
  wire := c.wire
  rim x p h := c.easel.larger.plan.totalIso _ (c.easel.ok_via _ (c.ok x p h))

/-- Comparison of old seed readings through the pushforward. -/
abbrev matching (v : c.P.Valid) : c.stamp.Matches :=
  c.frame.matching c.boosts v c.sound

theorem rim (v : c.P.Valid) (x : c.J.Obj) (p) (h : c.live x p) :
    ((c.matching v).iso x.val p h).hom ≫ₐ (c.rig.rim x p h).hom =
      c.stamp.ink.map (c.oldRim x p h).hom :=
  c.easel.tint_hom (c.ok x p h)

/-! ### Attach any thread to a vertex -/

/-- Literal auxiliary insertion keeps the same quota. -/
abbrev attach (x : c.J.Obj) (a : c.thread) : c.J.Obj :=
  ⟨c.P.H.attach x.val a, x.property⟩

/-- Thus we write the same h for liveness before and after attachment. -/
theorem live_attach (x : c.J.Obj) (a) (p) :
    c.live (c.attach x a) p ↔ c.live x p := Iff.rfl

abbrev rollStep (x : c.J.Obj) (a : c.thread) (p : c.frame.book.Packet) (i : c.I) :
    IsoA (c.w x p i ⊗ₒ a.val i) (c.w (c.attach x a) p i) :=
  Rollout.step c.P.M i (c.P.bill.stamp.batch i) (x.val.val.atom i) _ _

abbrev inner (x : c.J.Obj) (a : c.thread) (p) (h : c.live x p) :
    IsoA (c.raw x p h ⊗ₒ a) (c.raw (c.attach x a) p h) :=
  Bench.Thread.iso _ _ (c.rollStep x a p)

abbrev annualStep (x : c.J.Obj) (a : c.thread) (p : c.frame.book.Packet) (i : c.I) :=
  (c.f.t.contract.mul _ _).trans (c.f.t.contract.iso (c.rollStep x a p i))

/-- Standard reading of an insertion: gather the spectator into the auxiliary wire,
in each year, via tensor symmetry and distribution (cf. Rollout.step). -/
abbrev step (x : c.J.Obj) (a : c.thread) (p) (h : c.live x p) :
    IsoA (c.wire x p h ⊗ₒ c.via a) (c.wire (c.attach x a) p h) :=
  (c.via.mul (c.raw x p h) a).trans (c.via.iso (c.inner x a p h))

theorem step_hom (x a p h) :
    (c.step x a p h).hom = c.plan.map _ _ (fun i => (c.annualStep x a p i).hom) :=
  (c.plan.map_seq _ _ _ _ _).symm

/-- An annual family of active arrows, in the larger coefficients. -/
abbrev Insertion (a b : c.thread) :=
  ∀ i, (c.E i).V.arr ((c.via a).rep i) ((c.via b).rep i)

section
variable {a b : c.thread}

def Holds (f : c.Insertion a b) : Prop :=
  ∀ᶠ i in c.U.f, (c.E i).V.stored.Supports (c.site i) (f i)

abbrev aggregate (f : c.Insertion a b) : c.R.stock.arr (c.via a) (c.via b) :=
  c.easel.larger.plan.map _ _ f

theorem supports_aggregate {f : c.Insertion a b} (h : c.Holds f) :
    c.R.stock.stored.Supports c.bank (c.aggregate f) :=
  c.R.supports_map c.site _ _ _ h

theorem lift (hb : c.store.Bank c.bank) (v : c.R.stock.arr (c.via a) (c.via b))
    (h : c.R.stock.stored.Supports c.bank v) :
    ∃ f : c.Insertion a b, c.Holds f ∧ c.aggregate f = v := by
  obtain ⟨f, hf, he⟩ := c.R.lift c.site hb _ _ v h
  exact ⟨f, .of_forall hf, he⟩

abbrev slice (f : Mor a b) (i) : Mor (a.val i) (b.val i) :=
  (Bench.fiber c.U c.P.M.bench i).map f

abbrev static (f : Mor a b) : c.Insertion a b :=
  fun i => (c.E i).V.F.map (c.f.t.contract.map (c.slice f i))

theorem holds_static (f : Mor a b) : c.Holds (c.static f) :=
  .of_forall fun i => (c.E i).V.stored.supports_passive ..

theorem aggregate_static (f : Mor a b) :
    c.aggregate (c.static f) = c.R.stock.F.map (c.via.map f) :=
  (c.R.map (c.via a) (c.via b) (fun i => c.f.t.contract.map (c.slice f i))).symm

/-! ### Constructing edges -/

abbrev grain (x : c.J.Obj) := x.val.val
abbrev aux (x : c.J.Obj) (i) := (c.grain x).aux i

/-- Pullback yearly larger stock, to bench wires. -/
abbrev pull (i) := (c.E i).V.pull c.f.t.contract

theorem pull_supports {i} {x y} (f : (c.pull i).arr x y) (t) :
    (c.pull i).stored.Supports t f ↔ (c.E i).V.stored.Supports t f :=
  (c.E i).V.supports_pull_transport c.f.t.contract ..

abbrev Shot (x y : c.J.Obj) :=
  ∀ i, Ent (c.P.M.R i) (c.pull i).A ((c.grain x).atom i) ((c.grain y).atom i)

variable {x y : c.J.Obj}

abbrev shot (e : c.J.edge x y) : c.Shot x y := e.val.shoot

def Supported (s : c.Shot x y) : Prop :=
  ∀ᶠ i in c.U.f, (c.pull i).stored.Supports (c.site i) (s i).arr

theorem supported (e : c.J.edge x y) : c.Supported (c.shot e) := by
  filter_upwards [c.marked, e.val.supports] with i m h
  exact (c.pull_supports ..).mpr (((c.E i).covers m _).mp h)

/-- At the required width inequality, any supported family of entries
gives an actual edge, with precisely those entries by definition. -/
abbrev make (x y) (w : (c.grain x).width ≤ (c.grain y).width)
    (s : c.Shot x y) (h : c.Supported s) : c.J.edge x y := by
  refine ⟨⟨s, w, ?_⟩, .inr ⟨x.property, y.property⟩⟩
  filter_upwards [c.marked, h] with i m v
  exact ((c.E i).covers m _).mpr ((c.pull_supports ..).mp v)

/-- Right-whisker the annual entries. -/
def plus (e : c.J.edge x y) (a : c.thread) : c.J.edge (c.attach x a) (c.attach y a) :=
  c.make _ _ e.val.width
    (fun i => (c.shot e i).whiskR (a.val i))
    ((c.supported e).mono fun i h => Annual.supports_whiskR (c.pull i).stored _ h)

abbrev atWord (x y : c.J.Obj) (g : (c.grain x).w = (c.grain y).w)
    (w : (c.grain x).width = (c.grain y).width)
    (k : ∀ i, (c.pull i).arr (c.aux x i) (c.aux y i))
    (h : ∀ᶠ i in c.U.f, (c.pull i).stored.Supports (c.site i) (k i)) :
    c.J.edge x y :=
  c.make x y w.le
    (fun i => Ent.ofEq _ _ (congrArg deg (congrFun g i)) (k i))
    (h.mono fun _ hk => Annual.supports_ofEq _ _ hk)

/-- Insert the given family in the spectator slot. -/
def enter (x : c.J.Obj) (f : c.Insertion a b) (h : c.Holds f) :
    c.J.edge (c.attach x a) (c.attach x b) :=
  c.atWord _ _ rfl rfl (fun i => (c.pull i).A.wl (c.aux x i) (f i))
    (h.mono fun _ hf => ((c.pull_supports ..).mpr hf).wl _)

/-- Insert a thread arrow. -/
abbrev push (x : c.J.Obj) (f : Mor a b) :=
  c.enter x (c.static f) (c.holds_static f)

theorem shot_push (x : c.J.Obj) (f : Mor a b) (i : c.I) :
    c.shot (c.push x f) i = Ent.ofEq _ _ (by rfl)
      ((c.pull i).F.map (c.aux x i ◁ₐ c.slice f i)) := by
  erw [← (c.pull i).A.wl_passive (c.aux x i) (c.slice f i)]
  rfl

/-- Remove the thread unit by the right unitor on auxiliaries. -/
def drop (x : c.J.Obj) : c.J.edge (c.attach x (tUnit c.thread)) x :=
  c.atWord _ _ rfl rfl
    (fun i => (c.pull i).F.map (tRUnit (c.aux x i)).hom)
    (.of_forall fun i => (c.pull i).stored.supports_passive ..)

/-- Combine threads by the associator on auxiliaries. -/
def combine (x : c.J.Obj) (a b : c.thread) :
    c.J.edge (c.attach (c.attach x a) b) (c.attach x (a ⊗ₒ b)) :=
  c.atWord _ _ rfl rfl
    (fun i => (c.pull i).F.map (tAssoc (c.aux x i) (a.val i) (b.val i)).hom)
    (.of_forall fun i => (c.pull i).stored.supports_passive ..)

end

/-- The rig works for Stage Right. It marks every attachment. Furthermore,
the placements `step` (in the live packets) read the attachment edges correctly,
including constraint edges. -/
structure Result : Prop where
  good : c.rig.Good
  insert (x : c.J.Obj) (a : c.thread) : ∃ m : c.rig.Mark x (c.via a) (c.attach x a),
    ∀ p (h : c.live x p), m.step p h h = c.step x a p h
  spectate {x y} (e : c.J.edge x y) (a : c.thread) (p) (h : c.live x p) (k : c.live y p) :
    c.R.stock.A.wr (c.rig.edge e p h k) (c.via a) ≫ₐ c.R.stock.F.map (c.step y a p k).hom =
      c.R.stock.F.map (c.step x a p h).hom ≫ₐ c.rig.edge (c.plus e a) p h k
  insertArrow (x : c.J.Obj) {a b} (f : c.Insertion a b) (hf : c.Holds f) (p) (h : c.live x p) :
    c.R.stock.A.wl (c.wire x p h) (c.aggregate f) ≫ₐ c.R.stock.F.map (c.step x b p h).hom =
      c.R.stock.F.map (c.step x a p h).hom ≫ₐ c.rig.edge (c.enter x f hf) p h h
  last (x : c.J.Obj) (p) (h : c.live x p) :
    c.R.stock.F.map (c.wire x p h ◁ₐ c.via.unit.hom) ≫ₐ
      c.R.stock.F.map (c.step x (tUnit _) p h).hom ≫ₐ c.rig.edge (c.drop x) p h h =
    c.R.stock.F.map (tRUnit _).hom
  join (x : c.J.Obj) (a b : c.thread) (p) (h : c.live x p) :
    c.R.stock.F.map ((c.step x a p h).hom ▷ₐ c.via b) ≫ₐ
      c.R.stock.F.map (c.step (c.attach x a) b p h).hom ≫ₐ c.rig.edge (c.combine x a b) p h h =
    c.R.stock.F.map (tAssoc ..).hom ≫ₐ c.R.stock.F.map (_ ◁ₐ (c.via.mul a b).hom) ≫ₐ
      c.R.stock.F.map (c.step x (a ⊗ₒ b) p h).hom

end Case
end

class API : Prop where
  result [Serre.Available.{0}] (c : Case)
    (v : c.P.Valid) (b : c.store.Bank c.bank) : c.Result

end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw
