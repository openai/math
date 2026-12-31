module

public import OAI.NumberTheory.Langlands.DG.ChangeCells

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Rib
public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Law
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Pulse
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneCoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive

/-!
# Adjoining vacuum arrows on loose packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

/-- Inputs for padding. -/
structure StageL (S : Stock M) : Prop where
  ready : Littoral.Ready S.w S.v
  depot : S.Depot
  ideal : S.Ideal

variable {t : Term I Idle} {p q x : S.PacketL}

abbrev Patten.pkt (c : S.Patten t) : S.PacketL :=
  wider ⟨_,c.ok⟩

lemma compatL (a : S.Ideal) (d : Fresh S.U p.val.box q.val.box) :
    Compatible p q :=
  ⟨(boundL p).toBroadL.mul (boundL q).toBroadL d,
    a.mono (a.union (boundL p).policy (boundL q).policy)
      ((boundL p).clean.use_mul (boundL q).clean)⟩

@[implicit_reducible]
def ribL (d : Rib p.val.box q.val.box) (e : p.val.tag.width = q.val.tag.width) : p ≅ q :=
  arrowIso (goL.mp (rib_go d e)) (goL.mp (go e.ge d.uses_inv))
    (by rw [d.hom_inv]) (by rw [d.inv_hom])

section

private theorem whisk_iso (a : Compatible x p) (b : Compatible x q)
    (e : p ≅ q) : IsIso (whisk a b e.hom) :=
  ⟨whisk b a e.inv,by rw [← whisk_comp,Iso.hom_inv_id,whisk_id],
    by rw [← whisk_comp,Iso.inv_hom_id,whisk_id]⟩

variable [RoofLaw]

private abbrev IsoTest (f : p ⟶ q) := IsIso (S.testL.gen.map f)

private lemma via_tile {X : Board M Idle 1} (r : S.bookL.Runs X)
    (t : S.bookL.Tile X) (f : p ⟶ q)
    (e : r.cube.obj ⊥ ≅ p) (e' : r.cube.obj ⊤ ≅ q)
    (n : r.cube.map (hom bot_le) ≫ e'.hom = e.hom ≫ f)
    (a : Compatible x p) (b : Compatible x q)
    (d : ∀ v, Compatible x (r.cube.obj v)) :
    IsoTest (whisk a b f) := by
  have i : IsoTest (whisk (d ⊥) (d ⊤) (r.cube.map (hom bot_le))) := by
    refine S.testL.unit_of_null_cube (acted _ d) (S.testL.null_of_rel ?_) (hom (le_top (a := ⊥)))
    rw [← r.cube_wl d]
    exact ⟨_,_,_,t.wl r x.ok,rfl⟩
  have w : f = e.symm.hom ≫ r.cube.map (hom bot_le) ≫ e'.hom := by
    rw [n]; simp
  have i₁ := whisk_iso a (d ⊥) e.symm
  have i₂ := whisk_iso (d ⊤) b e'
  rw [w,whisk_comp _ (d ⊥),whisk_comp _ (d ⊤)]
  unfold IsoTest
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

variable (a : S.StageL) (c : S.Patten t)

/-- Pulse denominator, using whiskered tile and passive unitors.
Compare `FullTest.Stock.Word.pulse`. -/
private lemma pulse (g : Pulse M t.text) (h : S.E.Switch t.tag g)
    (fr : Fresh S.U x.val.box (t.sheet M).box)
    (db : Compatible x (wider (one a.ideal))) (dt : Compatible x c.pkt) :
    IsoTest (whisk db dt (S.bookL.arrow _ _ (Pulse.shot g))) := by
  let y : Upper.Word S.E := ⟨t,c.toOK⟩
  let l := y.launcher g
  have b := a.ready.key.basic
  have k := Upper.candidate (l := l) b (y.launcher_local g b h)
  have z (v) : (l.convoy.board.obj v).tag.width = 0 := by
    rw [Upper.tag_convoy]
    change level v • t.tag.width = 0
    rw [c.free,smul_zero]
  have eb : (l.convoy.board.obj ⊥).box.use = (one a.ideal).val.box.use := Upper.use_convoy ..
  have et : (l.convoy.board.obj ⊤).box.use = (t.sheet M).box.use := Upper.use_convoy ..
  have run : S.bookL.Runs l.convoy.board := by
    apply Inclusion.runs
    refine ⟨fun v => ⟨.ofParcel (S.E.ok_iff.mp (k.ok v)),?_⟩,
      fun {v w} d => go ((z v).trans (z w).symm).le (k.legal d).1, k.runs.comm⟩
    rcases Upper.vbit v with rfl|rfl
    · rw [eb]; exact (ok _).policy
    · rw [et]; exact c.ok.policy
  have cast : S.Cast l.convoy :=
    ⟨fun m s => ⟨_,k.motion m s⟩, k.sound.mono fun _ t k => (t k).1⟩
  refine via_tile run (.root run (.inr ⟨_,cast,.inl ⟨rfl,c.free⟩, rfl⟩)) _
    (ribL (Upper.unitor l ⊥) (z ⊥)) (ribL (Upper.unitor l ⊤) ((z ⊤).trans c.free.symm))
    ?_ db dt ?_
  · refine arrow_square (run.go _)
      (goL.mp (go c.free.ge h.legal.1))
      (goL.mp (rib_go (q := 1) (Upper.unitor l ⊥) (z ⊥)))
      (goL.mp (rib_go (q := t.sheet M) (Upper.unitor l ⊤) ((z ⊤).trans c.free.symm))) ?_
    change ((l.convoy.board.map bot_le).seq (Upper.unitor l ⊤).hom).Same S.U
      ((Upper.unitor l ⊥).hom.seq (l.board.map (le_top (a := ⊥))))
    rw [← Upper.unitor_nat]
  · intro v
    refine compatL a.ideal ?_
    change Fresh S.U _ (l.convoy.board.obj v).box
    rcases Upper.vbit v with rfl|rfl <;> unfold Fresh
    · rw [eb]; exact fresh_unit.mono fun _ j => j.symm
    · rw [et]; exact fr

end

/-- Data for padding and its arrow. -/
structure Spur (S : Stock M) where
  t : Term I Idle
  c : S.Patten t
  g : Pulse M t.text
  switch : S.E.Switch t.tag g
  ore : Ore S.U g

abbrev Spur.shot (u : S.Spur) := Pulse.shot u.g

lemma StageL.build (a : S.StageL) {L : Set S.PacketL} (fin : L.Finite)
    {b} (bank : BankZone S.U b) (le : b ≤ S.w.region) :
    ∃ u : S.Spur, (∀ x ∈ L, Lace u.t x) ∧ u.shot.Uses S.U b := by
  obtain ⟨t,c,h⟩ := patten a.depot a.ideal fin
  have k := a.ready.key
  obtain ⟨g,o,v⟩ := ore (fun i => (k.aboard.furnished i).supply) bank t.text
  refine ⟨⟨t,c,g,?_,o⟩,h,v⟩
  refine k.switch g c.toOK ⟨c.free,Subsingleton.elim ..⟩ (v.mono (.of_forall le)) ?_
  apply k.aboard.toFoundation.vacant c.usage.toAllowed
  · rw [← c.free]; exact c.toWordTag.approaches_word
  exact o.mono fun _ h => h _

namespace Spur

variable (u : S.Spur)

abbrev on (x : S.PacketL) := Lace u.t x

@[implicit_reducible]
def step (d : u.on x) : S.Packet := ⟨_,d.ok⟩

abbrev shotAt (x : S.PacketL) := adjoin x.val.box u.shot

lemma width (d : u.on x) : (u.step d).val.tag.width = x.val.tag.width :=
  u.c.right _

lemma lab (d : u.on x) : S.test.label (u.step d) = S.testL.label x :=
  congrArg S.F.pack (u.width d)

lemma foil (d : u.on x) : Foil S.U (u.shotAt x) :=
  (u.ore.foil u.c.nonneg).adjoin (boundL x).clean d.fresh

lemma equalRank (d : u.on x) : S.test.rank (u.step d) = S.testL.rank x :=
  ((u.foil d).rank_eq S.v.mask).symm

lemma legal (d : u.on x) :
    S.bookL.Go false x.val (u.step d).val (u.shotAt x) :=
  goL.mp (go (u.width d).ge (adjoin_uses u.switch.legal.1))

abbrev den (d : u.on x) : x ⟶ wider (u.step d) :=
  S.bookL.arrow _ _ (u.shotAt x)

lemma unit [RoofLaw] (a : S.StageL) (d : u.on x) :
    IsIso (S.testL.gen.map (u.den d)) := by
  let p := wider (one a.ideal)
  have db : Compatible x p := compatL a.ideal (fresh_unit.mono fun _ e => e.symm)
  have dt : Compatible x u.c.pkt := okL d.ok
  let e : pair db ≅ x := ribL (Rib.right _) (add_zero ..)
  have w : u.den d = e.inv ≫ whisk db dt (S.bookL.arrow _ _ u.shot) := by
    have k : S.book.Go false p.val u.c.pkt.val u.shot :=
      go u.c.free.ge u.switch.legal.1
    rw [whisk_arrow _ _ (goL.mp k)]
    exact (S.bookL.arrow_comp (p := x) (q := pair db) (r := pair dt)
      (goL.mp (go (add_zero _).ge (Rib.right _).uses_inv))
      (goL.mp (go_wl k _))).symm
  have i := pulse a u.c u.g u.switch d.fresh db dt
  rw [w,Functor.map_comp]
  infer_instance

section
variable (d : u.on p) (e : u.on q)

abbrev map (f : p ⟶ q) : u.step d ⟶ u.step e :=
  S.book.arrow _ _ ((S.bookL.rep f).wr _)

lemma map_arrow {f} (h : S.bookL.Go false p.val q.val f) :
    u.map d e (S.bookL.arrow _ _ f) = S.book.arrow _ _ (f.wr _) := by
  rw [← sub_eq_zero,map,← map_sub,← MX.wr_sub]
  exact S.book.arrow_zero _ _ (go_wr (goL.mpr (S.bookL.go_rep_arrow_sub _ _ h)) _)

lemma square (f : p ⟶ q) {r t}
    (v : (S.bookL.rep f).Uses S.U r) (w : u.shot.Uses S.U t)
    (n : ∀ᶠ i in S.U.f, Disjoint (t i) (r i)) :
    u.den d ≫ S.inclusion.f.map (u.map d e f) = f ≫ u.den e := by
  have h := S.bookL.go_rep f
  rw [← S.bookL.arrow_rep f,map_arrow _ _ _ h]
  change _ ≫ Inclusion.widen _ = _
  rw [Inclusion.widen_arrow (go_wr (goL.mpr h) _)]
  exact arrow_square (u.legal d) (u.legal e) h
    (goL.mp (go_wr (goL.mpr h) _)) (adjoin_nat v w n)

end

@[implicit_reducible]
def climb : FullDom u.on ⥤ S.Packet where
  obj p := u.step p.ok
  map {p q} := u.map p.ok q.ok
  map_id p := by
    change u.map _ _ (𝟙 p.val) = _
    rw [← S.bookL.arrow_id, map_arrow _ _ _ (.id _), MX.wr_id]
    exact S.book.arrow_id _
  map_comp {p q r} f g := by
    change u.map _ _ ((show p.val ⟶ q.val from f) ≫ g) = _
    have h := S.bookL.go_rep (show p.val ⟶ q.val from f)
    have k := S.bookL.go_rep (show q.val ⟶ r.val from g)
    rw [S.bookL.comp_eq,map_arrow _ _ _ (.seq q.val.ok h k),MX.wr_seq]
    exact (S.book.arrow_comp
      (p := u.step p.ok) (q := u.step q.ok) (r := u.step r.ok)
      (go_wr (goL.mpr h) _) (go_wr (goL.mpr k) _)).symm

instance : u.climb.Additive := by
  refine ⟨fun {p q} f g => ?_⟩
  change u.map _ _ ((show p.val ⟶ q.val from f)+g) = _
  rw [map,map_add,MX.wr_add,map_add]
  rfl

end Spur

/-! ### Augment a complex -/

abbrev inc (S : Stock M) := cpx.map S.inclusion.f

open cpx

/-- Padding chosen for this whole complex. -/
structure Hoist (X : S.testL.Tw.Obj) where
  u : S.Spur
  cover : Cover X u.on
  square i j :
    u.den (cover i) ≫ S.inclusion.f.map (u.map _ _ (X.d i j)) =
    X.d i j ≫ u.den (cover j)

theorem StageL.hoist (a : S.StageL) (X : S.testL.Tw.Obj) :
    Nonempty (Hoist X) := by
  obtain ⟨_,_,k,l,n,v⟩ := subbank a.ready.key.basic.bank
    (fun i : X.idx × X.idx => S.bookL.rep (X.d i.1 i.2))
  obtain ⟨u,c,w⟩ := a.build (Set.finite_range X.cell) k l
  exact ⟨u, fun i => c _ ⟨_,rfl⟩, fun i j => u.square _ _ _ (v (i,j)) w n⟩

namespace Hoist

variable {X : S.testL.Tw.Obj} (z : Hoist X)

@[implicit_reducible]
def target : S.test.Tw.Obj :=
  (cpx.map z.u.climb).obj (scope _ _ z.cover)

abbrev loose := S.inc.obj z.target

def arrow : X ⟶ z.loose :=
  S.testL.Tw.π (along _ _ (Equiv.refl _) (fun _ => rfl)
    (fun i => z.u.den (z.cover i)) z.square)

variable [RoofLaw]

theorem unit (a : S.StageL) : IsIso (S.testL.q.h.map z.arrow) :=
  isIso_along X z.loose.cell z.loose.d z.loose.d_zero z.loose.d_sq
    (fun i => z.u.den (z.cover i)) z.square S.testL.q
    (fun _ => z.u.unit a _)

lemma null_iff (a : S.StageL) : S.testL.null X ↔ S.testL.null z.loose := by
  have := z.unit a
  let i := asIso (S.testL.q.h.map z.arrow)
  rw [S.testL.null_iff,S.testL.null_iff]
  exact ⟨fun h => h.of_iso i.symm, fun h => h.of_iso i⟩

end Hoist

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
