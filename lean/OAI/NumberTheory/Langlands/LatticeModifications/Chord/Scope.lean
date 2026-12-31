module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Crank
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device

/-!
# Observing a device
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open _root_.CategoryTheory DG Kneeboard

variable {E : DGCat.{0}} {D : Device E} {C : Type*} [Category* C]

abbrev Knuckle (D : Device E) (X) := D.L.h.obj X ≅ D.R.h.obj X

abbrev Knuckle.cell {D : Device E} {X} (i : Knuckle D X) : D.Cell := ⟨X, i⟩

structure Scope (D : Device E) (p : D.M.Obj ⥤ C) (f g : E.Obj ⥤ C) where
  src : D.L.h ⋙ p ≅ f
  tgt : D.R.h ⋙ p ≅ g

namespace Scope

variable {p : D.M.Obj ⥤ C} {f g : E.Obj ⥤ C} (s : Scope D p f g)
variable {x y : D.Cell}

def see (x : D.Cell) : f.obj x.X ≅ g.obj x.X :=
  s.src.symm.app _ ≪≫ p.mapIso x.slide ≪≫ s.tgt.app _

private theorem conjugate {a b c d : E.Obj ⥤ C}
    (m : a ≅ b) (n : c ≅ d) {X Y} {i : X ⟶ Y}
    (u : b.obj X ≅ c.obj X) (v : b.obj Y ≅ c.obj Y)
    (h : b.map i ≫ v.hom = u.hom ≫ c.map i) :
    a.map i ≫ (m.app _ ≪≫ v ≪≫ n.app _).hom = (m.app _ ≪≫ u ≪≫ n.app _).hom ≫ d.map i := by
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, NatTrans.naturality_assoc]
  rw [← Category.assoc (b.map i), h, Category.assoc, n.hom.naturality]

theorem seen {i} (h : Device.Joint x y i) :
    f.map i ≫ (s.see y).hom = (s.see x).hom ≫ g.map i := by
  refine conjugate s.src.symm s.tgt (i := i) (p.mapIso x.slide) (p.mapIso y.slide) ?_
  have e := congrArg p.map h
  rw [p.map_comp, p.map_comp] at e
  exact e

variable {X Y : E.Obj}

def back (X) (β : f.obj X ≅ g.obj X) :
    p.obj (D.L.h.obj X) ≅ p.obj (D.R.h.obj X) :=
  s.src.app _ ≪≫ β ≪≫ s.tgt.symm.app _

def Fits (x : D.Cell) (β : f.obj x.X ≅ g.obj x.X) : Prop :=
  p.map x.slide.hom = (s.back x.X β).hom

theorem join
    (a : Double p (D.L.h.obj x.X) (D.R.h.obj y.X))
    {β δ} (u : s.Fits x β) (v : s.Fits y δ)
    {i : x.X ⟶ y.X} (h : f.map i ≫ δ.hom = β.hom ≫ g.map i) :
    Device.Joint x y i := by
  apply a.1
  rw [p.map_comp, p.map_comp, show _ = _ from u, show _ = _ from v]
  exact conjugate s.src s.tgt.symm β δ h

theorem seat (P : D.M.Obj → Prop)
    (a : ∀ ⦃x y⦄, P x → P y → Double p x y)
    (l : P (D.L.h.obj X)) (r : P (D.R.h.obj X))
    (β : f.obj X ≅ g.obj X) :
    ∃ i : Knuckle D X, s.Fits i.cell β :=
  Double.liftIso (a l l) (a l r) (a r l) (a r r) (s.back X β)

theorem flex (P : Ray D.M.Obj → Prop)
    (a : ∀ ⦃x y⦄, P x → P y → Double (Ray.mapping p) x y)
    (X : Ray E.Obj)
    (l : P (X.map D.L.h)) (r : P (X.map D.R.h))
    (β : ∀ t, f.obj (X.obj t) ≅ g.obj (X.obj t))
    (h : ∀ i, f.map (X.seg i) ≫ (β _).hom = (β _).hom ≫ g.map (X.seg i)) :
    ∃ b : ∀ t, Knuckle D (X.obj t), (∀ t, s.Fits (b t).cell (β t)) ∧
      ∀ i : Seg, Device.Joint (b i.l).cell (b i.r).cell (X.seg i) := by
  let j : ((X.map D.L.h).map p).Link ((X.map D.R.h).map p) :=
    ⟨fun t => s.back _ (β t), fun i => conjugate s.src s.tgt.symm _ _ (h i)⟩
  obtain ⟨k, e⟩ := Double.liftIso (a l l) (a l r) (a r l) (a r r) j.iso
  exact ⟨fun t => (Ray.peek t).mapIso k, fun t => congrArg (Ray.peek t).map e,
    fun i => k.hom.nat i⟩

end Scope

namespace Crank

variable {C : DGCat.{0}} [Stable C] {G : Graph} (A : G.Rep (Enh C C))

-- Bundle the two whiskering enhancements with specifications, so the
-- diagram implementations needn't be unfolded in later checks.
structure SetUp (A : G.Rep (Enh C C)) where
  lhs : Enh (C ⇉ C) (G.shape ⤇ (C ⇉ C))
  rhs : Enh (C ⇉ C) (G.shape ⤇ (C ⇉ C))
  src : lhs.h ⋙ air C C G ≅ low A C
  tgt : rhs.h ⋙ air C C G ≅ high A C
  pre F a : (lhs.h.obj F).ob a = (A.obj a).comp F
  post F a : (rhs.h.obj F).ob a = F.comp (A.obj a)

omit [Stable C] in
theorem equipped : Nonempty (SetUp A) :=
  ⟨L A C, R A C, (left A).some, (right A).some, fun _ _ => rfl, fun _ _ => rfl⟩

def setUp (A : G.Rep (Enh C C)) := (equipped A).some

def device : Device (C ⇉ C) where
  M := G.shape ⤇ (C ⇉ C)
  L := (setUp A).lhs
  R := (setUp A).rhs

lemma left_obj (F) (a) :
    ((device A).L.h.obj F).ob a = (A.obj a).comp F := (setUp A).pre ..

lemma right_obj (F) (a) :
    ((device A).R.h.obj F).ob a = F.comp (A.obj a) := (setUp A).post ..

def scope : Scope (device A) (air C C G) (low A C) (high A C) :=
  ⟨(setUp A).src, (setUp A).tgt⟩

end Crank
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
