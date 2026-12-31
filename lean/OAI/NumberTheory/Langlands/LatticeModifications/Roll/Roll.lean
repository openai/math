module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait

/-! # Passing around rolls and positive-domain comparisons -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Roll

open CategoryTheory Filter DG

variable {T S A B : Type*}
  [Category* T] [Category* S] [Category* A] [Category* B]
  {G H : Graph}

variable (R : Roll G T A)

def pre (f : Graph.Map H G) : Roll H T A where
  live i := R.live (f.obj i)
  obj i := R.obj (f.obj i)
  map i := R.map (f.obj i)
  stroke e := R.stroke (f.map e)

def trim (q : G.Obj → T → Prop) : Roll G T A :=
  { R with live := fun i t => R.live i t ∧ q i t }

def via (F : S ⥤ T) : Roll G S A where
  live i t := R.live i (F.obj t)
  obj i t := R.obj i (F.obj t)
  map i _ _ k := R.map i (F.map k)
  stroke e t := R.stroke e (F.obj t)

def post (F : A ⥤ B) : Roll G T B where
  live := R.live
  obj i t := F.obj (R.obj i t)
  map i _ _ k := F.map (R.map i k)
  stroke e t := F.map (R.stroke e t)

/-- R restricts to R', up to iso. -/
structure Match (R' : Roll G T A) where
  live {i t} : R'.live i t → R.live i t
  iso (i t) : R'.live i t → (R.obj i t ≅ R'.obj i t)
  test (i) {t u} (k : t ⟶ u) (ht : R'.live i t) (hu : R'.live i u) :
    R.map i k ≫ (iso i u hu).hom = (iso i t ht).hom ≫ R'.map i k
  edge {i j} (e : G.edge i j) (t) (hi : R'.live i t) (hj : R'.live j t) :
    R.stroke e t ≫ (iso j t hj).hom = (iso i t hi).hom ≫ R'.stroke e t

attribute [reassoc] Match.test Match.edge

def matchTrim (q : G.Obj → T → Prop) : R.Match (R.trim q) where
  live h := h.1
  iso _ _ _ := Iso.refl _
  test _ _ _ _ _ _ := by simp [trim]
  edge _ _ _ _ := by simp [trim]

def matchPost {F K : A ⥤ B} (w : F ≅ K) : (R.post F).Match (R.post K) where
  live h := h
  iso _ _ _ := w.app _
  test _ _ _ _ _ _ := w.hom.naturality _
  edge _ _ _ _ := w.hom.naturality _

variable {R} {R' R'' : Roll G T A}

def Match.trans (a : R.Match R') (b : R'.Match R'') : R.Match R'' where
  live h := a.live (b.live h)
  iso i t h := a.iso i t (b.live h) ≪≫ b.iso i t h
  test i _ _ k h g := by simp [a.test_assoc i k (b.live h) (b.live g), b.test i k h g]
  edge e t h g := by simp [a.edge_assoc e t (b.live h) (b.live g), b.edge e t h g]

def Match.post (a : R.Match R') (F : A ⥤ B) : (R.post F).Match (R'.post F) where
  live h := a.live h
  iso i t h := F.mapIso (a.iso i t h)
  test i _ _ k h g := by simpa only [Functor.map_comp] using! congrArg F.map (a.test i k h g)
  edge e t h g := by simpa only [Functor.map_comp] using! congrArg F.map (a.edge e t h g)

namespace Frame

variable {x y : G.Rep (T ⥤ A)} (z : R.Frame x)

def pre (z : R.Frame x) (f : Graph.Map H G) : (R.pre f).Frame (x.pre f) where
  vertex _ := ⟨(z.vertex _).iso, (z.vertex _).naturality⟩
  naturality e := z.naturality (f.map e)

def restrict (z : R.Frame x) (a : R.Match R') : R'.Frame x where
  vertex i :=
    { iso := fun t h => (z.vertex i).iso t (a.live h) ≪≫ a.iso i t h
      naturality := fun k h g => by
        simp [(z.vertex i).naturality_assoc k (a.live h) (a.live g), a.test i k h g] }
  naturality e t h g := by
    simp [z.naturality_assoc e t (a.live h) (a.live g), a.edge e t h g]

def via (z : R.Frame x) (F : S ⥤ T) :
    (R.via F).Frame (x.post ((Functor.whiskeringLeft _ _ _).obj F)) where
  vertex i := ⟨fun _ => (z.vertex i).iso _, fun k => (z.vertex i).naturality (F.map k)⟩
  naturality e _ := z.naturality e _

def post (z : R.Frame x) (F : A ⥤ B) :
    (R.post F).Frame (x.post ((Functor.whiskeringRight _ _ _).obj F)) where
  vertex i :=
    { iso := fun t h => F.mapIso ((z.vertex i).iso t h)
      naturality := fun k h g => by
        simpa only [Functor.map_comp] using! congrArg F.map ((z.vertex i).naturality k h g) }
  naturality e t h g := by simpa only [Functor.map_comp] using! congrArg F.map (z.naturality e t h g)

def ofIso (z : R.Frame x) (a : y ≅ x) : R.Frame y where
  vertex i :=
    { iso := fun t h => (Graph.Rep.isoAt a i).app t ≪≫ (z.vertex i).iso t h
      naturality := fun k h g => by
        simp only [Iso.trans_hom, Category.assoc]
        have n := (Graph.Rep.isoAt a i).hom.naturality_assoc k (((z.vertex i).iso _ g).hom)
        exact n.trans (by rw [(z.vertex i).naturality k h g]; rfl) }
  naturality e t h g := by
    simp only [Iso.trans_hom, Category.assoc]
    have n := congrArg (fun v => v.app t) (a.hom.naturality e)
    simp only [NatTrans.comp_app] at n
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) n).trans (by rw [Category.assoc, z.naturality e t h g]; rfl)

end Frame
end OAI.NumberTheory.Langlands.LatticeModifications.Roll
