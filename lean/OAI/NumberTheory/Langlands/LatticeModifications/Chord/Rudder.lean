module

public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-!
# Actor framing on graph representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG Graph Rep

variable {Q G : Graph} {C : Type*} [Category* C]

structure Rudder (Q G : Graph) where
  turn (a : G.Obj) : Q.Map Q
  push {a b} (f : G.edge a b) (i : Q.Obj) : Q.edge ((turn a).obj i) ((turn b).obj i)

structure Handle (r : Rudder Q G) (α : G.Rep (C ⥤ C)) (X : Q.Rep C) where
  grip (a) : (postF (α.obj a)).obj X ≅ (preF (r.turn a)).obj X
  lift {a b} (e : G.edge a b) (i : Q.Obj) :
    (α.map e).app (X.obj i) ≫ (grip b).hom.app i =
      (grip a).hom.app i ≫ X.map (r.push e i)

namespace Handle
set_option backward.isDefEq.respectTransparency.types false in
attribute [reassoc] lift

variable {r : Rudder Q G} {α : G.Rep (C ⥤ C)} {X Y Z : Q.Rep C}
variable {d : Handle r α X} {e : Handle r α Y} {k : Handle r α Z}

structure Locks (d : Handle r α X) (e : Handle r α Y) (f : X ⟶ Y) : Prop where
  fix (a) :
    (postF (α.obj a)).map f ≫ (e.grip a).hom =
      (d.grip a).hom ≫ (preF (r.turn a)).map f

attribute [reassoc] Locks.fix

theorem Locks.id (d : Handle r α X) : d.Locks d (𝟙 X) := ⟨fun _ => by simp⟩

theorem Locks.comp {f g} (s : d.Locks e f) (t : e.Locks k g) : d.Locks k (f ≫ g) :=
  ⟨fun _ => by simp [t.fix, s.fix_assoc]⟩

theorem Locks.inv {f : X ≅ Y} (s : d.Locks e f.hom) : e.Locks d f.inv :=
  ⟨fun a => (cancel_epi ((postF (α.obj a)).map f.hom)).mp (by
    rw [s.fix_assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp)⟩

def key (d : Handle r α X) (a) (i) :
    (α.obj a).obj (X.obj i) ≅ X.obj ((r.turn a).obj i) := isoAt (d.grip a) i

@[reassoc] theorem turn (d : Handle r α X) {a b} (R : G.edge a b) (i) :
    (α.map R).app (X.obj i) ≫ (d.key b i).hom =
      (d.key a i).hom ≫ X.map (r.push R i) := d.lift R i

def pull (e : Handle r α Y) (p : X ≅ Y) : Handle r α X where
  grip a := (postF _).mapIso p ≪≫ e.grip a ≪≫ (preF _).mapIso p.symm
  lift {a b} g i := by
    change _ ≫ (α.obj b).map (p.hom.app i) ≫ (e.key b i).hom ≫ p.inv.app _ =
      ((α.obj a).map (p.hom.app i) ≫ (e.key a i).hom ≫ p.inv.app _) ≫ _
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc, e.turn_assoc,
      p.inv.naturality, Category.assoc, Category.assoc]

theorem pull_lock (e : Handle r α Y) (p : X ≅ Y) : (e.pull p).Locks e p.hom :=
  ⟨fun _ => by simp [pull]⟩

@[reassoc]
theorem Locks.key {f} (h : d.Locks e f) (a i) :
    (α.obj a).map (f.app i) ≫ (e.key a i).hom =
      (d.key a i).hom ≫ f.app _ := congrArg (fun p => p.app i) (h.fix a)


/-- α after F -/
def downwash (α : G.Rep (C ⥤ C)) (X : Q.Rep C) : (C ⥤ C) ⥤ G.Rep (Q.Rep C) :=
  Functor.whiskeringLeft C C C ⋙ α.postMap ⋙ postF X.postMap

/-- F after α -/
def upwash (α : G.Rep (C ⥤ C)) (X : Q.Rep C) : (C ⥤ C) ⥤ G.Rep (Q.Rep C) :=
  Functor.whiskeringRight C C C ⋙ α.postMap ⋙ postF X.postMap

def bank (d : Handle r α X) {F : C ⥤ C} (e : Handle r α (X.post F)) :
    (downwash α X).obj F ≅ (upwash α X).obj F :=
  isoMk (fun a => e.grip a ≪≫ (postF F).mapIso (d.grip a).symm) <| by
    intro a b g
    ext i
    change (α.map g).app (F.obj (X.obj i)) ≫ (e.key b i).hom ≫ F.map (d.key b i).inv =
      ((e.key a i).hom ≫ F.map (d.key a i).inv) ≫ F.map ((α.map g).app (X.obj i))
    rw [← Category.assoc]
    refine Eq.trans (congrArg (· ≫ F.map (d.key b i).inv) (e.turn g i)) ?_
    change ((e.key a i).hom ≫ F.map (X.map _)) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
    congr 2
    rw [Iso.eq_inv_comp, ← Category.assoc, ← d.turn]
    simp

theorem bank_id (d : Handle r α X) (a i) :
    ((d.bank (F := 𝟭 C) d).hom.app a).app i = 𝟙 ((α.obj a).obj (X.obj i)) :=
  (d.key a i).hom_inv_id

theorem bank_nat (d : Handle r α X) {F H : C ⥤ C} {e : Handle r α (X.post F)}
    {k : Handle r α (X.post H)} {η : F ⟶ H} (h : e.Locks k (X.postMap.map η)) :
    (downwash α X).map η ≫ (d.bank k).hom =
      (d.bank e).hom ≫ (upwash α X).map η := by
  ext a i
  change (α.obj a).map (η.app (X.obj i)) ≫ (k.key a i).hom ≫ H.map (d.key a i).inv =
    ((e.key a i).hom ≫ F.map (d.key a i).inv) ≫ η.app _
  rw [← Category.assoc]
  refine Eq.trans (congrArg (· ≫ H.map (d.key a i).inv) (h.key a i)) ?_
  change ((e.key a i).hom ≫ η.app _) ≫ _ = _
  rw [Category.assoc, Category.assoc, η.naturality]

end Handle
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
