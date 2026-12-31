module

public import Mathlib.CategoryTheory.NatIso

/-!
# Rows

Syntax for a coupon with claims indexed by masks. Merely the
multikronecker-quiver representation category written out, to
reduce projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open CategoryTheory

/-- Source, target and a family of arrows. -/
structure Row (M : Type*) (C : Type*) [Category* C] where
  src : C
  tgt : C
  cash : M → (src ⟶ tgt)

namespace Row

variable {M : Type*}
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

structure Hom (r s : Row M C) where
  src : r.src ⟶ s.src
  tgt : r.tgt ⟶ s.tgt
  comm : ∀ a : M, r.cash a ≫ tgt = src ≫ s.cash a

variable {r s t : Row M C}

attribute [reassoc] Hom.comm

instance : Category (Row M C) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.src ≫ g.src, f.tgt ≫ g.tgt, fun a => by
    rw [f.comm_assoc, g.comm, Category.assoc]⟩

@[ext]
theorem hom_ext (f g : r ⟶ s) (hs : f.src = g.src) (ht : f.tgt = g.tgt) : f = g := by
  cases f; cases g
  cases hs; cases ht
  rfl

@[simp] theorem id_src (r : Row M C) : (𝟙 r : r ⟶ r).src = 𝟙 _ := rfl
@[simp] theorem id_tgt (r : Row M C) : (𝟙 r : r ⟶ r).tgt = 𝟙 _ := rfl

@[simp] theorem comp_src (f : r ⟶ s) (g : s ⟶ t) :
    (f ≫ g).src = f.src ≫ g.src := rfl

@[simp] theorem comp_tgt (f : r ⟶ s) (g : s ⟶ t) :
    (f ≫ g).tgt = f.tgt ≫ g.tgt := rfl

@[simps]
abbrev srcF : Row M C ⥤ C where
  obj := src
  map f := f.src

@[simps]
abbrev tgtF : Row M C ⥤ C where
  obj := tgt
  map f := f.tgt

@[simps]
def cashF (a : M) : (srcF : Row M C ⥤ C) ⟶ tgtF where
  app r := r.cash a
  naturality _ _ f := (f.comm a).symm

instance isIso_src (f : r ⟶ s) [IsIso f] : IsIso f.src := srcF.map_isIso f
instance isIso_tgt (f : r ⟶ s) [IsIso f] : IsIso f.tgt := tgtF.map_isIso f

@[simps!]
def srcIso (e : r ≅ s) : r.src ≅ s.src := srcF.mapIso e

@[simps!]
def tgtIso (e : r ≅ s) : r.tgt ≅ s.tgt := tgtF.mapIso e

@[simps]
def isoMk (e : r.src ≅ s.src) (j : r.tgt ≅ s.tgt)
    (w : ∀ a, r.cash a ≫ j.hom = e.hom ≫ s.cash a) : r ≅ s where
  hom := ⟨e.hom, j.hom, w⟩
  inv := ⟨e.inv, j.inv, fun a => by
    rw [← cancel_mono j.hom, Category.assoc, Category.assoc, w]
    simp⟩

theorem isIso_of (f : r ⟶ s) [IsIso f.src] [IsIso f.tgt] : IsIso f :=
  (isoMk (asIso f.src) (asIso f.tgt) f.comm).isIso_hom

/-- Apply a functor to both corners. -/
@[simps]
abbrev map (r : Row M C) (F : C ⥤ D) : Row M D where
  src := F.obj r.src
  tgt := F.obj r.tgt
  cash a := F.map (r.cash a)

@[simps]
def mapHom (f : r ⟶ s) (F : C ⥤ D) : r.map F ⟶ s.map F where
  src := F.map f.src
  tgt := F.map f.tgt
  comm a := by simpa only [F.map_comp] using congrArg F.map (f.comm a)

abbrev mapF (F : C ⥤ D) : Row M C ⥤ Row M D where
  obj r := r.map F
  map f := mapHom f F
  map_id _ := hom_ext _ _ (F.map_id _) (F.map_id _)
  map_comp _ _ := hom_ext _ _ (F.map_comp _ _) (F.map_comp _ _)

@[simps!]
def mapIso (e : r ≅ s) (F : C ⥤ D) : r.map F ≅ s.map F := (mapF F).mapIso e

@[simps]
def move (r : Row M C) {F G : C ⥤ D} (f : F ⟶ G) : r.map F ⟶ r.map G where
  src := f.app _
  tgt := f.app _
  comm _ := f.naturality _

@[simps]
def moveIso (r : Row M C) {F G : C ⥤ D} (e : F ≅ G) : r.map F ≅ r.map G where
  hom := r.move e.hom
  inv := r.move e.inv
  hom_inv_id := hom_ext _ _
    (NatTrans.congr_app e.hom_inv_id _) (NatTrans.congr_app e.hom_inv_id _)
  inv_hom_id := hom_ext _ _
    (NatTrans.congr_app e.inv_hom_id _) (NatTrans.congr_app e.inv_hom_id _)

/-- A property on both corners. -/
def Both (p : C → Prop) (r : Row M C) : Prop := p r.src ∧ p r.tgt

/-- A relation on all four pairs of corners. -/
def Across (p : C → D → Prop) (r : Row M C) (s : Row M D) : Prop :=
  r.Both fun X => s.Both (p X)

lemma Both.mono {p q : C → Prop} (h : r.Both p) (g : ∀ X, p X → q X) : r.Both q :=
  ⟨g _ h.1, g _ h.2⟩

lemma Across.mono {s : Row M D} {p q : C → D → Prop}
    (h : r.Across p s) (g : ∀ X Y, p X Y → q X Y) : r.Across q s :=
  Both.mono h fun X k => Both.mono k (g X)

lemma map_bijective (F : C ⥤ D) (h : r.Across
    (fun X Y => Function.Bijective (F.map (X := X) (Y := Y))) s) :
    Function.Bijective (fun f : r ⟶ s => mapHom f F) := by
  constructor
  · intro f g e
    exact hom_ext _ _ (h.1.1.1 (congrArg Hom.src e)) (h.2.2.1 (congrArg Hom.tgt e))
  · intro g
    obtain ⟨x,hx⟩ := h.1.1.2 g.src
    obtain ⟨y,hy⟩ := h.2.2.2 g.tgt
    exact ⟨⟨x,y,fun a => h.1.2.1 (by rw [F.map_comp, F.map_comp, hx, hy]; exact g.comm a)⟩,
      hom_ext _ _ hx hy⟩


lemma map_ess (F : C ⥤ D) {x y : C} {r : Row M D}
    (ix : F.obj x ≅ r.src) (iy : F.obj y ≅ r.tgt)
    (h : Function.Surjective (F.map (X := x) (Y := y))) :
    ∃ f : M → (x ⟶ y), ∃ e : (Row.mk x y f).map F ≅ r,
      e.hom.src = ix.hom ∧ e.hom.tgt = iy.hom := by
  choose f hf using fun a => h (ix.hom ≫ r.cash a ≫ iy.inv)
  refine ⟨f, isoMk ix iy (fun a => ?_), rfl, rfl⟩
  change F.map (f a) ≫ _ = _
  rw [hf]
  simp

section app

@[simps]
abbrev app (r : Row M (C ⥤ D)) (x : C) : Row M D where
  src := r.src.obj x
  tgt := r.tgt.obj x
  cash a := (r.cash a).app x

@[simps]
def go (r : Row M (C ⥤ D)) {x y : C} (f : x ⟶ y) : r.app x ⟶ r.app y where
  src := r.src.map f
  tgt := r.tgt.map f
  comm a := ((r.cash a).naturality f).symm

abbrev play (r : Row M (C ⥤ D)) : C ⥤ Row M D where
  obj := r.app
  map := r.go
  map_id x := hom_ext _ _ (r.src.map_id x) (r.tgt.map_id x)
  map_comp f g := hom_ext _ _ (r.src.map_comp f g) (r.tgt.map_comp f g)

abbrev pack (F : C ⥤ Row M D) : Row M (C ⥤ D) where
  src := F ⋙ srcF
  tgt := F ⋙ tgtF
  cash a := ⟨fun x => (F.obj x).cash a, fun _ _ f => ((F.map f).comm a).symm⟩

variable {r s : Row M (C ⥤ D)}

@[simps]
def Hom.app (g : r ⟶ s) (x : C) : r.app x ⟶ s.app x where
  src := g.src.app x
  tgt := g.tgt.app x
  comm a := NatTrans.congr_app (g.comm a) x

@[reassoc] lemma Hom.naturality (g : r ⟶ s) {x y : C} (f : x ⟶ y) :
    r.go f ≫ g.app y = g.app x ≫ s.go f :=
  hom_ext _ _ (g.src.naturality f) (g.tgt.naturality f)


@[simps!]
def isoMkApp (e : ∀ x, r.app x ≅ s.app x)
    (h : ∀ {x y} (f : x ⟶ y), r.go f ≫ (e y).hom = (e x).hom ≫ s.go f) :
    r ≅ s :=
  isoMk
    (NatIso.ofComponents (fun x => srcIso (e x)) (fun f => congrArg Hom.src (h f)))
    (NatIso.ofComponents (fun x => tgtIso (e x)) (fun f => congrArg Hom.tgt (h f)))
    (fun a => NatTrans.ext (funext fun x => (e x).hom.comm a))

@[simps!]
def appIso (e : r ≅ s) (x : C) : r.app x ≅ s.app x :=
  isoMk ((srcIso e).app x) ((tgtIso e).app x) (e.hom.app x).comm

end app

end Row

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
