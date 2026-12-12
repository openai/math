module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Cartesian arrows of good pairs

Characteristic and base independent. Only the schemes are required to base
change (not the labels of divisors). Parallel to `SFT.Cart`.
-/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.SnPair

variable {S T V : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ V}
variable {X Y Z : SnPair S} {X' Y' Z' : SnPair T} {X'' Y'' : SnPair V}

structure Cart (u : S ⟶ T) (X : SnPair S) (X' : SnPair T) where
  bar : SFT.Cart u X.bar X'.bar
  U : SFT.Cart u X.U X'.U
  comm : U.Comm bar X.j X'.j

namespace Cart

@[ext] lemma ext {a b : Cart u X X'} (h : a.bar = b.bar) : a = b := by
  have : a.U = b.U := SFT.Cart.ext (by
    rw [← cancel_mono X'.j.hom, ← a.comm.eq, ← b.comm.eq, h])
  cases a; cases b; cases h; cases this; rfl

def Comm (a : Cart u X X') (b : Cart u Y Y') (f : X ⟶ Y) (g : X' ⟶ Y') :=
  a.bar.Comm b.bar f.bar g.bar

variable {a : Cart u X X'} {b : Cart u Y Y'} {c : Cart u Z Z'}
  {f : X ⟶ Y} {g : X' ⟶ Y'}

lemma Comm.bar (h : a.Comm b f g) : a.bar.Comm b.bar f.bar g.bar := h

lemma Comm.U (h : a.Comm b f g) : a.U.Comm b.U f.U g.U := by
  unfold SFT.Cart.Comm
  rw [← cancel_mono Y'.j.hom, Category.assoc, Category.assoc,
    ← b.comm.eq, f.comm_hom_assoc, g.comm_hom,
    h.bar.eq, a.comm.eq_assoc]

lemma comm_id (a : Cart u X X') : a.Comm a (𝟙 _) (𝟙 _) := a.bar.comm_id

lemma Comm.comp {f' : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (h : a.Comm b f g) (k : b.Comm c f' g') :
    a.Comm c (f ≫ f') (g ≫ g') :=
  h.bar.comp k.bar

lemma Comm.unique {f₁ : X ⟶ Y} (h : a.Comm b f g) (k : a.Comm b f₁ g) : f = f₁ :=
  Hom.ext (h.bar.unique k.bar)

@[simps]
def liftMap (a : Cart u X X') (b : Cart u Y Y') (g : X' ⟶ Y') : X ⟶ Y where
  bar := a.bar.liftMap b.bar g.bar
  U := a.U.liftMap b.U g.U
  comm := by
    refine ((a.U.comm_liftMap b.U g.U).comp b.comm).unique ?_
    rw [g.comm]
    exact a.comm.comp (a.bar.comm_liftMap b.bar g.bar)

lemma comm_liftMap (a : Cart u X X') (b : Cart u Y Y') (g : X' ⟶ Y') :
    a.Comm b (a.liftMap b g) g :=
  a.bar.comm_liftMap b.bar g.bar

lemma Comm.liftMap_eq (h : a.Comm b f g) : a.liftMap b g = f :=
  (a.comm_liftMap b g).unique h

@[simp] lemma liftMap_id (a : Cart u X X') :
    a.liftMap a (𝟙 _) = 𝟙 _ := a.comm_id.liftMap_eq

lemma liftMap_comp (a : Cart u X X') (b : Cart u Y Y') (c : Cart u Z Z')
    (g : X' ⟶ Y') (k : Y' ⟶ Z') :
    a.liftMap b g ≫ b.liftMap c k = a.liftMap c (g ≫ k) :=
  ((a.comm_liftMap b g).comp (b.comm_liftMap c k)).liftMap_eq.symm

def liftIso (a : Cart u X X') (b : Cart u Y Y') (e : X' ≅ Y') : X ≅ Y where
  hom := a.liftMap b e.hom
  inv := b.liftMap a e.inv
  hom_inv_id := by rw [liftMap_comp, e.hom_inv_id, liftMap_id]
  inv_hom_id := by rw [liftMap_comp, e.inv_hom_id, liftMap_id]

instance (a : Cart u X X') (b : Cart u Y Y') (g : X' ⟶ Y') [IsIso g] :
    IsIso (a.liftMap b g) :=
  (a.liftIso b (asIso g)).isIso_hom

def iso (a : Cart u X X') (b : Cart u Y X') : X ≅ Y :=
  a.liftIso b (Iso.refl _)

lemma comm_iso (a : Cart u X X') (b : Cart u Y X') :
    a.Comm b (a.iso b).hom (𝟙 _) := a.comm_liftMap b _

@[simp] lemma iso_hom_bar (a : Cart u X X') (b : Cart u Y X') :
    (a.iso b).hom.bar = (a.bar.iso b.bar).hom := rfl
@[simp] lemma iso_inv_bar (a : Cart u X X') (b : Cart u Y X') :
    (a.iso b).inv.bar = (a.bar.iso b.bar).inv := rfl
@[simp] lemma iso_hom_U (a : Cart u X X') (b : Cart u Y X') :
    (a.iso b).hom.U = (a.U.iso b.U).hom := rfl
@[simp] lemma iso_inv_U (a : Cart u X X') (b : Cart u Y X') :
    (a.iso b).inv.U = (a.U.iso b.U).inv := rfl

lemma Comm.iso_natural {R W : SnPair S} {r : Cart u R X'} {w : Cart u W Y'}
    {k : R ⟶ W} (h : a.Comm b f g) (h' : r.Comm w k g) :
    f ≫ (b.iso w).hom = (a.iso r).hom ≫ k :=
  Hom.ext (h.bar.iso_natural h'.bar)

@[simps]
def id (X : SnPair S) : Cart (𝟙 S) X X where
  bar := .id _
  U := .id _
  comm := SFT.Cart.comm_refl X.j

lemma comm_refl (f : X ⟶ Y) : (id X).Comm (id Y) f f :=
  SFT.Cart.comm_refl f.bar

@[simps]
def comp (a : Cart u X X') (a' : Cart v X' X'') : Cart (u ≫ v) X X'' where
  bar := a.bar.comp a'.bar
  U := a.U.comp a'.U
  comm := a.comm.trans a'.comm

lemma Comm.trans {a' : Cart v X' X''} {b' : Cart v Y' Y''} {g' : X'' ⟶ Y''}
    (h : a.Comm b f g) (k : a'.Comm b' g g') :
    (a.comp a').Comm (b.comp b') f g' :=
  h.bar.trans k.bar

@[simps]
def cast (a : Cart u X X') {u' : S ⟶ T} (e : u = u') : Cart u' X X' where
  bar := a.bar.cast e
  U := a.U.cast e
  comm := a.comm.cast e

lemma Comm.cast (h : a.Comm b f g) {u' : S ⟶ T} (e : u = u') :
    (a.cast e).Comm (b.cast e) f g := h

end Cart
end OAI.NumberTheory.Transcendence.SnPair
