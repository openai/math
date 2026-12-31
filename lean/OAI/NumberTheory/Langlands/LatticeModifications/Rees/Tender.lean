module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Honest
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack.Realize

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open _root_.CategoryTheory DG
open scoped Ac

private theorem pull_add {X C D : Type} [SmallCategory X] [SmallCategory C] [SmallCategory D]
    [Preadditive X] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.Faithful]
    (G : X ⥤ C) (h : (G ⋙ F).Additive) : G.Additive where
  map_add := by
    intro _ _ f g
    apply F.map_injective
    rw [F.map_add]
    exact h.map_add

theorem Track.honest_of_under
    {S X Y : Type} [SmallCategory S] [Preadditive S]
    [SmallCategory X] [Preadditive X] [SmallCategory Y] [Preadditive Y]
    {d : S → X → Prop} {e : S → Y → Prop}
    {C : Ac.{0}} {D : Type} [SmallCategory D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.Faithful]
    (t : Track (arcs (Trip d e)) C) (f : Trip d e ⥤ D)
    (i : ∀ x, f.obj x ≅ F.obj (t.obj x))
    (q : ∀ {x y} (a : x ⟶ y), f.map a ≫ (i y).hom = (i x).hom ≫ F.map (t.map a))
    (m : Trip.Multi f) :
    t.Honest := by
  have h : t.Lawful := by
    constructor
    · intro x
      apply F.map_injective
      erw [← cancel_epi (i x).hom, ← q, f.map_id, F.map_id, Category.id_comp, Category.comp_id]
    · intro x y z a b
      apply F.map_injective
      erw [← cancel_epi (i x).hom, ← q, f.map_comp, Category.assoc, q, ← Category.assoc,
        q, Category.assoc, F.map_comp]
  have w : Trip.Multi (h.diagram ⋙ F) := m.of_iso (NatIso.ofComponents i q)
  exact ⟨h, fun x y => pull_add F _ (w.addS x y),
    fun x => pull_add F _ (w.addX x), fun x => pull_add F _ (w.addY x)⟩

open Peak PIT Supply Lab Wall

namespace Kiosk

variable {r : Roster} {S : Wall.Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {P : High v} {R : Crown v}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type}
  {b : Bourse x y H K}
  {h : ℚ} {i : Peak.Side} {l : Deck (passive x y i)}

abbrev stall (w : Kiosk B) (p : Duo x y v) (h) (i) (l) :=
  w.rack x y ((p.C+1)*h) i l

/-- A covered, paid lane. -/
structure Tender (p : Duo x y v) (P : High v) (b : Bourse x y H K)
    (s : w.Source A b.base ((p.C+1)*h) i l) : Prop where
  cover : w.Cover p P h i l
  pays : Pays b s


variable {s : w.Source A b.base ((p.C+1)*h) i l}

def selection (s : w.Source A b.base ((p.C+1)*h) i l) :
    Run (arcs (w.stall p h i l).trip) (Lots (x := x) (y := y)) where
  obj := packet
  map f := (s.hits _ _ f).choose

def picking {t : Track (Lots (x := x) (y := y)) H.C}
    {g} (r : w.Receipt A t s.chosen g) (k : (t.pre (selection (p := p) (b := b) s)).Lawful) :
    g ≅ k.diagram ⋙ A.up :=
  NatIso.ofComponents r.iso (fun f => r.square _ _ _ _ (s.hits _ _ f).choose_spec)

namespace Tender

variable (t : Tender p P b s)

@[instance_reducible]
def log (t : Tender p P b s) (a : (w.stall p h i l).trip) : Bracket.Log p h :=
  ⟨packet a,t.cover.1 a⟩

def edge (t : Tender p P b s)
    {a d} {f : a ⟶ d} {m} (k : s.chosen a d f m) : b.Edge p P h (t.log a) (t.log d) :=
  ⟨m,t.pays _ _ _ _ k,t.cover.2 _ _ _ _ (s.witness _ _ _ _ k)⟩

@[instance_reducible]
def run (t : Tender p P b s) : Run (arcs (w.stall p h i l).trip) (b.Edge p P h) where
  obj := t.log
  map f := t.edge (s.hits _ _ f).choose_spec

abbrev stem := (b.root p P h).pre t.run
abbrev pluck (j) := (b.fiber p P h j).pre t.run

variable [A.up.Faithful]

theorem honestRoot : t.stem.Honest :=
  Track.honest_of_under A.up _ _ s.receipt.iso
    (fun f => s.receipt.square _ _ _ _ (s.hits _ _ f).choose_spec) s.multi

variable [Serre.Available.{0}] (u : b.Valid p P R)
include u

theorem honest (j) : (t.pluck j).Honest := by
  have g : Track.Joint (fun k => (u.map j k).pre t.run) :=
    fun a => u.joint j (t.log a)
  exact g.honest t.honestRoot

@[instance_reducible]
def ripe (t : Tender p P b s) (u : b.Valid p P R) (j) :=
  (t.honest u j).diagram ⋙ A.up

lemma map_eq (j) {a d} {f : a ⟶ d} {m} (k : s.chosen a d f m) :
    (t.pluck j).map f = (b.delta j).map m := by
  have l := (s.hits a d f).choose_spec
  have z : b.base.map (t.edge l).val = b.base.map (t.edge k).val := by
    apply A.up.map_injective
    exact (cancel_epi (s.receipt.iso a).hom).mp
      ((s.receipt.square _ _ _ _ l).symm.trans (s.receipt.square _ _ _ _ k))
  refine u.joint j (t.log a) fun n => ?_
  exact ((u.natural j n (t.edge l)).symm.trans (congrArg (· ≫ₐ _) z)).trans
    (u.natural j n (t.edge k))

def stemIso (t : Tender p P b s) :
    ((w.stall p h i l).reify _).obj s.pref ≅ t.honestRoot.diagram ⋙ A.up :=
  picking (s := s) (p := p) (b := b) s.receipt t.honestRoot.law

def link (t : Tender p P b s) (u : b.Valid p P R) (j) (k : K) :
    ((w.stall p h i l).reify _).obj s.pref ⟶ t.ripe u j :=
  t.stemIso.hom ≫ Functor.whiskerRight (((u.map j k).pre t.run).diagram t.honestRoot.law (t.honest u j).law) A.up


def slips (t : Tender p P b s) (u : b.Valid p P R) (j)
    {F} (e : F ≅ t.ripe u j) :
    w.Receipt A (b.delta j) s.chosen F where
  iso a := e.app a
  square a d f m k := by
    rw [← t.map_eq u j k]
    exact e.hom.naturality f

def glimpse (t : Tender p P b s) (u : b.Valid p P R) (j : Window h)
    (o : Oxygen A b j s) :
    ((w.stall p h i l).glance _).obj o.pack ≅ t.ripe u j :=
  picking (s := s) (p := p) (b := b) o.receipt (t.honest u j).law

end Tender


private lemma fetch {C X : Type} [SmallCategory C] [SmallCategory X]
    {D : DGCat.{0}} [Stable D]
    {E : C ⥤ X ⥤ D.Obj} (h : QuietFF E) (Y : C)
    {F} (e : E.obj Y ≅ F) {L} (w : E.obj L ⟶ F) (q : Quiet (E.obj L) F) :
    ∃ g : L ⟶ Y, ∀ a, (E.map g).app a ≫ (e.app a).hom = w.app a := by
  obtain ⟨g,k⟩ := (h (q.of_iso (.refl _) e.symm)).surjective (w ≫ e.inv)
  exact ⟨g, fun a => by rw [k,NatTrans.comp_app]; simp⟩

private lemma fetch_comp {B C X : Type} [SmallCategory B] [SmallCategory C] [SmallCategory X]
    {D : DGCat.{0}} [Stable D]
    {E : C ⥤ X ⥤ D.Obj} (h : QuietFF E) (G : B ⥤ C) (Y : B)
    {F} (e : (G ⋙ E).obj Y ≅ F) {L} (w : E.obj L ⟶ F) (q : Quiet (E.obj L) F) :
    ∃ g : L ⟶ G.obj Y, ∀ a, (E.map g).app a ≫ (e.app a).hom = w.app a :=
  fetch h (G.obj Y) e w q

private lemma lift_step {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {D : DGCat.{0}} [Stable D] (r : Rack S) (v : r.Valid) (F : r.Pack D)
    {X} (e : (r.glance _).obj F ≅ X) {L} (w : (r.reify _).obj L ⟶ X)
    (q : Quiet ((r.reify _).obj L) X) :
    ∃ g : L ⟶ (r.x.glance _).obj F,
      ∀ a, ((r.reify _).map g).app a ≫ (e.app a).hom = w.app a := by
  have ff : QuietFF (r.reify D) := v.room.quietFF
  unfold Rack.glance at *
  with_reducible exact fetch_comp ff (r.x.glance _) F e w q

theorem Tender.breathe [A.up.Faithful] [Serre.Available.{0}]
    (t : Tender p P b s) (u : b.Valid p P R)
    (v : (w.stall p h i l).Valid)
    (ok : ∀ X Y, A.metal.C.NoNeg (A.up.obj X) (A.up.obj Y))
    (j : Window h) (yes : (w.stall p h i l).Possible (t.ripe u j)) :
    Nonempty (Oxygen A b j s) := by
  obtain ⟨F,⟨e⟩⟩ := yes
  have q0 : Quiet (t.honestRoot.diagram ⋙ A.up) (t.ripe u j) :=
    fun _ _ => ok _ _
  have q := q0.of_iso t.stemIso.symm (.refl _)
  choose β k using fun k => lift_step _ v F e (t.link u j k) q
  exact ⟨F, β, t.slips u j e, k⟩

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
