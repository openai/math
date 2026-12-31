module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fixture

/-!
# Bent comparison

We compare two cloths along a sparse core. The core embeds in one graph;
each edge goes to a fraction P⁻¹ N in the other graph. The denominators
are only required to act invertibly on the graph generator representation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

structure Bend (J H : Graph) where
  obj : J.Obj → H.Obj
  peg {v w} : J.edge v w → H.edge (obj v) (obj v)
  num {v w} : J.edge v w → H.edge (obj v) (obj w)

variable {G H J : Graph} {T : Type} [SmallCategory T] {M : Type}
variable {X W Z : DGCat.{0}}

structure Bend.Carry (B : Bend J H) {C : Type} [SmallCategory C]
    (x : J.Rep C) (y : H.Rep C) where
  iso (v) : x.obj v ≅ y.obj (B.obj v)
  unit {v w} (e : J.edge v w) : IsIso (y.map (B.peg e))
  edge {v w} (e : J.edge v w) :
    y.map (B.peg e) ≫ (iso v).inv ≫ x.map e ≫ (iso w).hom = y.map (B.num e)


structure Lace (B : Bend J H) (a : Cloth J T M Z) (b : Cloth H T M Z) (l : Filter T) where
  ok : J.Obj → T → Prop
  high v : ∀ᶠ x in l, ok v x
  iso v x : ok v x → ((a.row v x).src ≅ (b.row (B.obj v) x).src)
  visa v x h : (a.row v x).Visa (b.row (B.obj v) x) (iso v x h).hom
  thread v {x y} (f : x ⟶ y) (h k) :
    a.thread v f ≫ (iso v y k).hom = (iso v x h).hom ≫ b.thread (B.obj v) f
  wire {v w} (e : J.edge v w) : ∀ᶠ x in l, ∀ h k,
    b.wire (B.peg e) x ≫ (iso v x h).inv ≫ a.wire e x ≫ (iso w x k).hom =
      b.wire (B.num e) x

namespace Lace

variable {B : Bend J H} {a c : Cloth J T M Z} {b b' : Cloth H T M Z} {l : Filter T}

lemma compare (p : Lace B a b l) (q : Lace B c b l)
    (u : ∀ {v w} (e : J.edge v w) x, IsIso (b.wire (B.peg e) x)) :
    a.Match c l := by
  refine Cloth.match_of (fun v => (p.high v).and (q.high v))
    (fun v x h => (p.iso v x h.1).hom ≫ (q.iso v x h.2).inv) ?_ ?_ ?_

  · intro v x y f h k
    rw [← Category.assoc, p.thread v f h.1 k.1, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, q.thread v f h.2 k.2, Iso.inv_hom_id_assoc]
  · intro v w e
    filter_upwards [p.wire e, q.wire e] with x hp hq h k
    have := u e x
    have sq := (cancel_epi _).mp ((hp h.1 k.1).trans (hq h.2 k.2).symm)
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc,
      ← sq, Iso.hom_inv_id_assoc]
  · intro v x h
    exact (p.visa ..).comp ((q.visa ..).inv _ (Iso.hom_inv_id _))

lemma trans (p : Lace B a b l) (eq : b.Equal b') :
    Nonempty (Lace B a b' l) := by
  obtain ⟨d⟩ := eq
  let i v x := Row.srcIso (d.iso v x)
  have t v {x y} (f : x ⟶ y) : b.thread v f ≫ (i v y).hom =
      (i v x).hom ≫ b'.thread v f := d.thread v f
  have r {v w} (e : H.edge v w) x : b.wire e x ≫ (i w x).hom =
      (i v x).hom ≫ b'.wire e x := d.wire e x
  refine ⟨⟨_, p.high, fun v x h => p.iso v x h ≪≫ i _ _, ?_, ?_, ?_⟩⟩
  · intro v x h; exact (p.visa v x h).comp ⟨d.iso _ _, rfl⟩

  · intro v x y f h k
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, p.thread v f h k,
      Category.assoc, t, Category.assoc]
  · intro v w e
    filter_upwards [p.wire e] with x hp h k
    rw [← cancel_epi (i (B.obj v) x).hom, Iso.trans_hom, Iso.trans_inv,
      ← Category.assoc, ← r, ← r, ← hp h k]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]



lemma match_sheet (p : Lace B a b l) {x : J.Rep X.Obj} {y : H.Rep X.Obj}
    (k : B.Carry x y) {n : Nick M X W} {q : T ⥤ W.Obj ⥤ Z.Obj}
    (eq : b.Equal (n.sheet y q)) : a.Match (n.sheet x q) l := by
  obtain ⟨d⟩ := p.trans eq
  let F t := n.src.h ⋙ q.obj t
  refine d.compare
    ⟨fun _ _ => True, fun _ => Eventually.of_forall (fun _ => trivial),
      fun v t _ => (F t).mapIso (k.iso v), ?_, ?_, ?_⟩ ?_
  · intro v t _
    exact ⟨Row.mapIso (n.plays.mapIso (k.iso v)) (q.obj t), rfl⟩
  · intro v _ _ f _ _
    exact ((q.map f).naturality (n.src.h.map (k.iso v).hom)).symm
  · intro v w e
    filter_upwards with t _ _
    have h := congrArg (F t).map (k.edge e)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
    exact h
  · intro v w e t
    have := k.unit e
    exact (F t).map_isIso (y.map (B.peg e))

end Lace


open PIT

variable {I : Type} {A : Machine I} (G : Grove A)

/-- Old cloth data for sparse comparison. -/
structure Spreads (x : G.graph.Rep X.Obj) (a : Cloth G.graph T M Z) (l : Filter T) :
    Prop where
  root : Nonempty (a.Root x)
  holds {v w} (e : G.graph.edge v w) : Bolted G x e → a.Holds l e

/-- Core for a comparison between graphs. -/
structure Core (x : G.graph.Rep X.Obj) {X' : DGCat.{0}}
    (y : H.Rep X'.Obj) (F : X.Obj ⥤ X'.Obj) where
  J : Graph
  map : J.Map G.graph
  fixture : Fixture G x map
  bend : Bend J H
  carry : Nonempty (bend.Carry ((x.post F).pre map) y)

variable {G} {X' Z' : DGCat.{0}}
variable {x : G.graph.Rep X.Obj} {y : H.Rep X'.Obj}
variable {a : Cloth G.graph T M Z} {l : Filter T}

lemma Spreads.post (s : Spreads G x a l) (F : Z.Obj ⥤ Z'.Obj) [F.Additive] :
    Spreads G x (a.post F) l :=
  ⟨⟨s.root.some.post F⟩, fun e h => (s.holds e h).post F⟩


lemma Spreads.match (s : Spreads G x a l)
    {F : Enh X X'} (k : Core G x y F.h)
    {b : Cloth H T M Z}
    (laced : Lace k.bend (a.pre k.map) b l)
    {n : Nick M X' W} {q : T ⥤ W.Obj ⥤ Z.Obj} [∀ t, (q.obj t).Additive]
    (eq : b.Equal (n.sheet y q)) :
    a.Match ((n.pre F).sheet x q) l := by
  refine Cloth.spread s.root.some (Nick.sheetRoot _ _ _) k.map k.fixture.resolves
    (Bolted G x) k.fixture.zigzag (fun e h => ⟨h.1, s.holds e h, Nick.sheet_holds _ _ _ _ e h.1⟩) ?_
  rw [Nick.sheet_pre]
  exact laced.match_sheet k.carry.some eq


lemma Core.match {F : Enh X X'} (k : Core G x y F.h)
    {b : Cloth H T M Z}
    (laced : Lace k.bend (a.pre k.map) b l)
    {m : Nick M X W} {n : Nick M X' W} {q : T ⥤ W.Obj ⥤ Z.Obj} [∀ t, (q.obj t).Additive]
    (ea : a.Equal (m.sheet x q))
    (eb : b.Equal (n.sheet y q)) :
    a.Match ((n.pre F).sheet x q) l := by
  apply (ea.match l).trans
  refine Cloth.spread (Nick.sheetRoot _ _ _) (Nick.sheetRoot _ _ _) k.map k.fixture.resolves
    (Bolted G x) k.fixture.zigzag
    (fun e h => ⟨h.1, Nick.sheet_holds _ _ _ _ e h.1, Nick.sheet_holds _ _ _ _ e h.1⟩) ?_
  rw [Nick.sheet_pre]
  exact ((ea.symm.match l).pre k.map).trans (laced.match_sheet k.carry.some eb)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
