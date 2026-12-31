module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey

/-!
# Reversing a sparse fixture
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG Filter

private lemma wire_back {C : Type} [SmallCategory C] {x y a b : C}
    {u : x ≅ a} {v : y ≅ b} {f : x ⟶ y} {g : a ⟶ b} {p : a ⟶ a} {q : x ⟶ x}
    (h : p ≫ u.inv ≫ f ≫ v.hom = g)
    (hp : p = 𝟙 _) (hq : q = 𝟙 _) :
    q ≫ u.hom ≫ g ≫ v.inv = f := by
  rw [hp,Category.id_comp] at h
  rw [hq, Category.id_comp, ← h]
  simp


section
variable {G H J : Graph}

abbrev Bend.right (b : Bend J H) : J.Map H := ⟨b.obj,b.num⟩

abbrev bent (m : J.Map G) (u : ∀ v, G.edge v v) : Bend J G :=
  ⟨m.obj,fun {_ _} _ => u _,m.map⟩

variable (b : Bend J H) (m : J.Map G) (u : ∀ v, G.edge v v)

lemma Lace.back {Z : DGCat.{0}} {T : Type} [SmallCategory T] {M : Type}
    {a : Cloth G T M Z} {c : Cloth H T M Z} {l : Filter T}
    (p : Lace b (a.pre m) c l)
    (i : ∀ v x, a.wire (u v) x = 𝟙 _)
    (j : ∀ {v w} (e : J.edge v w) x, c.wire (b.peg e) x = 𝟙 _) :
    Nonempty (Lace (bent m u) (c.pre b.right) a l) := by

  refine ⟨{
    ok := p.ok
    high := p.high
    iso := fun v x h => (p.iso v x h).symm
    visa := fun v x h => (p.visa v x h).inv _ (p.iso v x h).hom_inv_id
    thread := ?_
    wire := ?_ }⟩
  · intro v x y f h k
    change c.thread (b.obj v) f ≫ (p.iso v y k).inv =
      (p.iso v x h).inv ≫ (a.pre m).thread v f
    rw [← cancel_epi (p.iso v x h).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
      ← p.thread v f h k, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro v w e
    filter_upwards [p.wire e] with x hx
    exact fun h k => wire_back (hx h k) (j e x) (i _ _)


lemma Bend.Carry.back {X Y : Type} [SmallCategory X] [SmallCategory Y]
    (F : X ⥤ Y) (R : Y ⥤ X) (η : F ⋙ R ≅ 𝟭 _)
    {A : G.Rep X} {B : H.Rep Y}
    (c : b.Carry ((A.post F).pre m) B)
    (i : ∀ v, A.map (u v) = 𝟙 _)
    (j : ∀ {v w} (e : J.edge v w), B.map (b.peg e) = 𝟙 _) :
    Nonempty ((bent m u).Carry ((B.post R).pre b.right) A) := by
  refine ⟨{
    iso := fun v => (R.mapIso (c.iso v)).symm ≪≫ η.app _
    unit := fun {v w} e => by
      change IsIso (A.map (u _))
      rw [i]
      infer_instance
    edge := ?_ }⟩
  intro v w e
  change A.map (u _) ≫

    ((η.app _).inv ≫ R.map (c.iso v).hom) ≫
    R.map (B.map (b.num e)) ≫ (R.map (c.iso w).inv ≫ (η.app _).hom) = A.map (m.map e)
  have r : (c.iso v).hom ≫ B.map (b.num e) ≫ (c.iso w).inv = F.map (A.map (m.map e)) := by
    simpa using wire_back (c.edge e) (j e) (q := 𝟙 _) rfl
  erw [i, Category.id_comp, Category.assoc, ← R.map_comp_assoc, ← R.map_comp_assoc, Category.assoc, r]
  change η.inv.app _ ≫ (F ⋙ R).map _ ≫ η.hom.app _ = _
  erw [η.hom.naturality, Iso.inv_hom_id_app_assoc, Functor.id_map]

end


namespace Trolley
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {G : Face} {h : Perch x U F G m} {G' : Face} {h' : Perch x' U' F' G' m'}
variable {M : Type}
variable [GeneralizedBooleanAlgebra M] {t : Trolley h M} {t' : Trolley h' M}
variable {Z : DGCat.{0}} {X : h.X ⟶ h'.X}
open Bandstand Drape


variable {L : h.Y ⟶ Z} {R : h'.Y ⟶ Z} {d : Unit → ℕ} {σ} {p : h.tX.Pencil d σ}
  {σ'} {p' : h'.tX.Pencil d σ'} {k : Perch.Core X}

lemma Backing.peg_id (a : t.Backing)
    {v} (e : h.net.edge v v) (i : e.shoot = Shoot.id _ _) :
    h.rawGen.map e = 𝟙 _ ∧ h.posGen.map e = 𝟙 _ := by
  obtain ⟨u,j,l⟩ := a.peg v
  have : e = u := Hedge.Arrow.ext (i.trans j.symm)
  exact this ▸ l

lemma Backing.plain (a : t.Backing) {v} (e : h.net.edge v v) (i : e.shoot = Shoot.id _ _)
    (z : Probe.Line ℚ d) :
    ((t.SPlane p).post L.h).wire e z = 𝟙 _ := by
  change L.h.map ((t.hull.SAt _).src.h.map (h.rawGen.map e)) = _
  rw [(a.peg_id e i).1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma lace_back (a : t.Backing) (b : t'.Backing) (back : Perch.Core.Back k)
    (l : Lace k.bend (((t.SPlane p).post L.h).pre k.map) ((t'.SPlane p').post R.h) (lineHigh d))
    {Y : h'.X ⟶ h.X} (η : X.h ⋙ Y.h ≅ 𝟭 _) :
    ∃ k' : Perch.Core Y, Nonempty (Lace k'.bend (((t'.SPlane p').post R.h).pre k'.map)
      ((t.SPlane p).post L.h) (lineHigh d)) := by
  choose u plain _ iu using a.peg

  obtain ⟨c⟩ := k.carry
  exact ⟨{
    J := k.J
    map := k.bend.right
    fixture := back.fixture
    bend := bent k.map u
    carry := c.back _ _ _ _ _ η iu fun e => (b.peg_id _ (back.plain e)).2 },
    l.back _ _ _ (fun v => a.plain _ (plain v)) (fun e => b.plain _ (back.plain e))⟩

end Trolley
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
