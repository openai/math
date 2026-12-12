module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Cart
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Base change of good pairs -/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.SnPair

variable {S T V : Scheme.{0}} {u : S ⟶ T}

section Compact

lemma snc_compact (A : SFT S) [Smooth A.π] :
    A.π.SNC (fun i : Fin 0 => i.elim0) :=
  Scheme.Hom.snc_empty.mpr inferInstance

/-- The good pair with empty boundary. -/
@[implicit_reducible, simps]
def compact (A : SFT S) [Smooth A.π] [IsProjective A.π] : SnPair S where
  bar := A
  Label := Fin 0
  D i := i.elim0
  snc := snc_compact A
  U := A
  j := 𝟙 A
  range := by simp

instance (A : SFT S) [Smooth A.π] [IsProjective A.π] :
    IsEmpty (compact A).Label := (inferInstance : IsEmpty (Fin 0))

instance (X : SnPair S) [IsEmpty X.Label] : IsIso X.j := by
  apply +allowSynthFailures SFT.isIso_of_hom
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top _ <|
    top_unique (fun x _ => (X.range _).mpr fun i => isEmptyElim i)

@[simps!]
def toCompact {X : SnPair S} {A : SFT S} [Smooth A.π] [IsProjective A.π]
    (f : X.bar ⟶ A) : X ⟶ compact A where
  bar := f
  U := X.j ≫ f
  comm := Category.comp_id _

@[simps]
def compactMap {A B : SFT S} [Smooth A.π] [IsProjective A.π]
    [Smooth B.π] [IsProjective B.π] (f : A ⟶ B) :
    compact A ⟶ compact B where
  bar := f
  U := f
  comm := by simp

end Compact

lemma range_pullback {P X Y Z : Scheme.{0}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) :
    Set.range b = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd, ← h.isoPullback_inv_snd]
  change Set.range b = Set.range (b ∘ h.isoPullback.inv)
  exact (h.isoPullback.inv.surjective.range_comp b).symm

lemma snc_baseChange (X : SnPair T) (u : S ⟶ T) :
    (X.bar.baseChange u).π.SNC (fun i => (X.D i).comap (X.bar.cart u).hom) :=
  X.snc.baseChange (X.bar.cart u).pb

lemma projective_baseChange (X : SnPair T) (u : S ⟶ T) :
    IsProjective (X.bar.baseChange u).π :=
  .of_isPullback (X.bar.cart u).pb inferInstance

@[implicit_reducible, simps]
def baseChange (X : SnPair T) (u : S ⟶ T) : SnPair S where
  bar := X.bar.baseChange u
  Label := X.Label
  D i := (X.D i).comap (X.bar.cart u).hom
  snc := snc_baseChange ..
  projective := projective_baseChange ..
  U := X.U.baseChange u
  j := X.j.baseChange u
  openImm := MorphismProperty.of_isPullback (SFT.comm_baseChange X.j u).pb X.openImm
  range x := by
    rw [range_pullback (SFT.comm_baseChange X.j u).pb, Set.mem_preimage, X.range]
    simp only [Scheme.IdealSheafData.support_comap]
    rfl

@[simps]
def cart (X : SnPair T) (u : S ⟶ T) : Cart u (X.baseChange u) X where
  bar := X.bar.cart u
  U := X.U.cart u
  comm := SFT.comm_baseChange X.j u

variable {X Y Z : SnPair T}

@[implicit_reducible]
def Hom.baseChange (f : X ⟶ Y) (u : S ⟶ T) :
    X.baseChange u ⟶ Y.baseChange u where
  U := f.U.baseChange u
  bar := f.bar.baseChange u
  comm := ((X.cart u).liftMap (Y.cart u) f).comm

@[simp] lemma Hom.baseChange_U (f : X ⟶ Y) (u : S ⟶ T) :
    (f.baseChange u).U = f.U.baseChange u := rfl
@[simp] lemma Hom.baseChange_bar (f : X ⟶ Y) (u : S ⟶ T) :
    (f.baseChange u).bar = f.bar.baseChange u := rfl

lemma comm_baseChange (f : X ⟶ Y) (u : S ⟶ T) :
    (X.cart u).Comm (Y.cart u) (f.baseChange u) f :=
  (X.cart u).comm_liftMap (Y.cart u) f

@[simp] lemma baseChange_id :
    Hom.baseChange (𝟙 X) u = 𝟙 _ := (X.cart u).liftMap_id

@[simp] lemma baseChange_comp (f : X ⟶ Y) (g : Y ⟶ Z) (u : S ⟶ T) :
    (f ≫ g).baseChange u = f.baseChange u ≫ g.baseChange u :=
  ((X.cart u).liftMap_comp (Y.cart u) (Z.cart u) f g).symm

@[simps obj map]
def baseChangeFunctor (u : S ⟶ T) : SnPair T ⥤ SnPair S where
  obj X := X.baseChange u
  map f := f.baseChange u
  map_id _ := baseChange_id
  map_comp f g := baseChange_comp f g u

instance (f : X ⟶ Y) (u : S ⟶ T) [IsIso f] : IsIso (f.baseChange u) :=
  inferInstanceAs (IsIso ((baseChangeFunctor u).map f))

def baseChangeIdIso (X : SnPair S) : X.baseChange (𝟙 S) ≅ X :=
  (X.cart (𝟙 S)).iso (Cart.id X)

@[reassoc] lemma baseChangeIdIso_naturality (f : X ⟶ Y) :
    f.baseChange (𝟙 T) ≫ Y.baseChangeIdIso.hom = X.baseChangeIdIso.hom ≫ f :=
  (comm_baseChange f _).iso_natural (Cart.comm_refl f)

variable (u) (v : T ⟶ V) (w : S ⟶ V)

def baseChangeCompIso (A : SnPair V) (u : S ⟶ T) (v : T ⟶ V)
    (w : S ⟶ V) (e : u ≫ v = w) :
    (A.baseChange v).baseChange u ≅ A.baseChange w :=
  ((((A.baseChange v).cart u).comp (A.cart v)).cast e).iso (A.cart w)

variable {A B : SnPair V}

@[reassoc] lemma baseChangeCompIso_naturality (e : u ≫ v = w) (f : A ⟶ B) :
    (f.baseChange v).baseChange u ≫ (B.baseChangeCompIso u v w e).hom =
    (A.baseChangeCompIso u v w e).hom ≫ f.baseChange w :=
  (((comm_baseChange _ u).trans (comm_baseChange f v)).cast e).iso_natural
    (comm_baseChange f w)

@[simp] lemma baseChangeIdIso_hom_U :
    (A.baseChangeIdIso).hom.U =
      (A.U.baseChangeIdIso).hom := rfl

@[simp] lemma baseChangeIdIso_hom_bar :
    (A.baseChangeIdIso).hom.bar =
      (A.bar.baseChangeIdIso).hom := rfl

@[simp] lemma baseChangeIdIso_inv_U :
    (A.baseChangeIdIso).inv.U =
      (A.U.baseChangeIdIso).inv := rfl

@[simp] lemma baseChangeIdIso_inv_bar :
    (A.baseChangeIdIso).inv.bar =
      (A.bar.baseChangeIdIso).inv := rfl

@[simp] lemma baseChangeCompIso_hom_U (e : u ≫ v = w) :
    (A.baseChangeCompIso u v w e).hom.U =
      (A.U.baseChangeCompIso u v w e).hom := rfl

@[simp] lemma baseChangeCompIso_hom_bar (e : u ≫ v = w) :
    (A.baseChangeCompIso u v w e).hom.bar =
      (A.bar.baseChangeCompIso u v w e).hom := rfl

@[simp] lemma baseChangeCompIso_inv_U (e : u ≫ v = w) :
    (A.baseChangeCompIso u v w e).inv.U =
      (A.U.baseChangeCompIso u v w e).inv := rfl

@[simp] lemma baseChangeCompIso_inv_bar (e : u ≫ v = w) :
    (A.baseChangeCompIso u v w e).inv.bar =
      (A.bar.baseChangeCompIso u v w e).inv := rfl

end OAI.NumberTheory.Transcendence.SnPair
