module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Edges
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Trip
public import OAI.NumberTheory.Langlands.AcToCategory

/-!
# Honest Track data

A Track need not be a functor. For the positive triplet index, the condition
of being an honest multi-additive functor can be expressed by equations; so
it persists through PB paths, etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory
open scoped Ac


variable {C D : Ac.{0}} {S X Y : Type} [SmallCategory S]
    [SmallCategory X] [SmallCategory Y]

/-- Bridge additive functor conventions. -/
def viewAF (F : AF C D) : C ⥤ D where
  obj := F
  map := F.map
  map_id := F.map_aid
  map_comp := F.map_seq

instance (F : AF C D) : (viewAF F).Additive where
  map_add := fun {_ _ f g} => F.map_add f g

/-- Arrow quiver. -/
abbrev arcs (I : Type) [SmallCategory I] (x y : I) := x ⟶ y

def ofFunctor (F : S ⥤ C) : Track (arcs S) C where
  obj := F.obj
  map := F.map

namespace Track

section

structure Lawful (f : Track (arcs S) C) : Prop where
  id (s : S) : f.map (𝟙 s) = aid _
  comp {s t u : S} (a : s ⟶ t) (b : t ⟶ u) : f.map (a ≫ b) = f.map a ≫ₐ f.map b

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Rees.ofFunctor_lawful (F : S ⥤ C) : (ofFunctor F).Lawful :=
  ⟨F.map_id, F.map_comp⟩

variable {f g : Track (arcs S) C}

def Lawful.diagram (p : Lawful f) : S ⥤ C where
  obj := f.obj
  map := f.map
  map_id := p.id
  map_comp := p.comp

def Hom.diagram (i : Hom f g) (p : Lawful f) (q : Lawful g) :
    p.diagram ⟶ q.diagram :=
  ⟨i.app, fun _ _ u => i.natural u⟩

def Iso.diagram (i : Iso f g) (p : Lawful f) (q : Lawful g) :
    p.diagram ≅ q.diagram :=
  NatIso.ofComponents
    (fun x => ⟨_,_, (i.app x).hom_inv,(i.app x).inv_hom⟩)
    (fun u => i.natural u)

lemma Lawful.post (p : Lawful f) (F : AF C D) : Lawful (f.post F) :=
  ofFunctor_lawful (p.diagram ⋙ viewAF F)

end

variable [Preadditive S] [Preadditive X] [Preadditive Y]
    {d : S → X → Prop} {e : S → Y → Prop}

/-- Honest multi-additive functor. -/
structure Honest (f : Track (arcs (Trip d e)) C) : Prop where
  law : Lawful f
  multi : Trip.Multi law.diagram

variable {f g : Track (arcs (Trip d e)) C}

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Rees.Trip.Multi.honest {F : Trip d e ⥤ C} (m : Trip.Multi F) :
    (ofFunctor F).Honest :=
  ⟨ofFunctor_lawful F,m⟩

abbrev Honest.diagram (p : Honest f) := p.law.diagram

lemma Honest.post (p : Honest f) (F : AF C D) : Honest (f.post F) :=
  (p.multi.post (viewAF F)).honest

/-- Constructor: any equation true of all honest examples is true. -/
lemma honest (pass : ∀ {x y} (a b : Form (arcs (Trip d e)) x y),
    (∀ {A : Ac.{0}} {h : Track (arcs (Trip d e)) A},
      Honest h → h.val a = h.val b) → f.val a = f.val b) :
    Honest f := by
  have law : Lawful f :=
    ⟨fun x => pass (.edge (𝟙 x)) .id (fun m => m.law.id _),
      fun a b => pass (.edge (a ≫ b)) (.seq (.edge a) (.edge b)) (fun m => m.law.comp _ _)⟩

  have add {I : Type} [SmallCategory I] [Preadditive I]
      (r : I ⥤ Trip d e)
      (k : ∀ {A : Ac.{0}} {h : Track (arcs (Trip d e)) A} (p : Honest h),
        (r ⋙ p.diagram).Additive) :
      (r ⋙ law.diagram).Additive := by
    constructor
    intro x y u v
    refine pass (.edge (r.map (u+v))) (.add (.edge (r.map u)) (.edge (r.map v))) ?_
    intro A h m
    have := k m
    exact (r ⋙ m.diagram).map_add (f := u) (g := v)

  exact ⟨law,
    ⟨fun _ _ => add _ (fun m => m.multi.addS _ _),
     fun _ => add _ (fun m => m.multi.addX _),
     fun _ => add _ (fun m => m.multi.addY _)⟩⟩

lemma Joint.honest {I : Type*} {u : I → Hom f g} (h : Joint u) (p : Honest f) : Honest g :=
  Track.honest fun _ _ k => h.pass (k p)

lemma Iso.honest (i : Iso f g) (p : Honest f) : Honest g :=
  Track.honest fun _ _ k => i.pass (k p)

variable [Abel C]

lemma Bounce.honest {l} (h : Bounce f g l) (p : Honest f) (q : Honest l) : Honest g :=
  Track.honest fun _ _ k => h.pass (k p) (k q)

variable [Measured C] {T : Type} {U : UFrame T}

lemma seq_honest {f : T → Track (arcs (Trip d e)) C}
    (h : Fits U f) (p : ∀ t, Honest (f t)) : Honest (seq U f h) :=
  Track.honest fun _ _ k => seq_pass h fun _ => k (p _)

lemma Honest.diag [Serre.Available.{0}] (p : Honest f) (U : UFrame T) :
    Honest (f.diag U) :=
  Track.honest fun _ _ k => diag_pass U (k p)

end Track

open Track

variable [Preadditive S] [Preadditive X] [Preadditive Y]
    {d : S → X → Prop} {e : S → Y → Prop} [Abel C]
    {J : Type*} {δ : J → Track (arcs (Trip d e)) C}

lemma PBPath.honest {f g} (p : PBPath δ f g) (l : ∀ j, Honest (δ j)) (m : Honest f) :
    Honest g :=
  Track.honest fun _ _ k => p.pass (fun _ => k (l _)) (k m)

lemma Carries.honest [Serre.Available.{0}] [Measured C]
    {P T : Type} {V : UFrame P} {U : UFrame T} {ω}
    (p : Carries V U δ ω) (l : ∀ j, Honest (δ j)) (j) :
    Honest (ω j) :=
  Track.honest fun _ _ k => p.pass (fun _ => k (l _)) j

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
