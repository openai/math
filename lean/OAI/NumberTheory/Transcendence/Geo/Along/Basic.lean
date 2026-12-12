module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Free

/-!
# Base change of cells of schemes

Let `A : Cell (SFT S)`, `B : Cell (SFT T)`, `C : Cell (SFT U)`, `u : S ⟶ T`.

* `A.bare : Cell Scheme` forgetful.
* `B.bch u : Cell (SFT S)` base change.
* `Along A B u`: maps over `u`. Implemented as `f.hom : A ⟶ B.bch u`.
* `f.base : A.bare ⟶ B.bare` forgetful. To prove identities of maps
  over fixed `u`, `apply Along.base_injective; simp` often suffices.
  This hides all associators. At entry level use `Spot` API as in
  `Cell.Map`. While working with entries it can help to set:
```
attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_comp_obj OAI.NumberTheory.Transcendence.Cell.functor_id_obj
attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'
```
* Composition `f.comp g`, or `f.comp' g w e` with `e : u ≫ v = w`.
  Also `f.lcomp a` precomposition by a map over `S`, `f.rcomp b`
  postcomposition by a map over `T`. `Along.vert` identifies maps over
  `S` with maps along `𝟙 S`. `f.cast` to cast along equality of base maps.
* `f.IsCart`: cartesian. Not a class. `B.bc u` canonical cartesian map
  from `B.bch u`. `g` cartesian? `hg.lift f u e` unique map along `u` whose
  composite (via `e`) with `g` is `f`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_comp_obj OAI.NumberTheory.Transcendence.Cell.functor_id_obj

universe u

namespace AlgebraicGeometry.SFT

variable {S T U : Scheme.{u}}

def bcId (S : Scheme.{u}) : baseChangeFunctor (𝟙 S) ≅ 𝟭 (SFT S) :=
  NatIso.ofComponents baseChangeIdIso (fun f => baseChangeIdIso_naturality f)

def bcComp (u : S ⟶ T) (v : T ⟶ U) (w : S ⟶ U) (e : u ≫ v = w) :
    baseChangeFunctor v ⋙ baseChangeFunctor u ≅ baseChangeFunctor w :=
  NatIso.ofComponents (fun X => X.baseChangeCompIso u v w e)
    (fun f => baseChangeCompIso_naturality u v w e f)

def bcForget (u : S ⟶ T) : baseChangeFunctor u ⋙ forget S ⟶ forget T where
  app X := (X.cart u).hom
  naturality _ _ f := baseChange_cart f u

@[simp] lemma bcId_app (X : SFT S) : (bcId S).app X = X.baseChangeIdIso := rfl
@[simp] lemma bcId_hom_app (X : SFT S) : (bcId S).hom.app X = X.baseChangeIdIso.hom := rfl
@[simp] lemma bcId_inv_app (X : SFT S) : (bcId S).inv.app X = X.baseChangeIdIso.inv := rfl

@[simp] lemma bcForget_app (u : S ⟶ T) (X : SFT T) :
    (bcForget u).app X = (X.cart u).hom := rfl

variable (u : S ⟶ T) (v : T ⟶ U) (w : S ⟶ U)

@[simp] lemma bcComp_app (e : u ≫ v = w) (X : SFT U) :
    (bcComp u v w e).app X = X.baseChangeCompIso u v w e := rfl
@[simp] lemma bcComp_hom_app (e : u ≫ v = w) (X : SFT U) :
    (bcComp u v w e).hom.app X = (X.baseChangeCompIso u v w e).hom := rfl
@[simp] lemma bcComp_inv_app (e : u ≫ v = w) (X : SFT U) :
    (bcComp u v w e).inv.app X = (X.baseChangeCompIso u v w e).inv := rfl

-- Versions for dsimp with the local transparency settings mentioned above.
lemma forget_obj' (X : SFT S) : (forget S).obj X = X.X := rfl
lemma baseChangeFunctor_obj' (X : SFT T) :
    (baseChangeFunctor u).obj X = X.baseChange u := rfl

end AlgebraicGeometry.SFT

attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'

namespace OAI.NumberTheory.Transcendence.Cell

variable {S T U V : Scheme.{u}}
  {A A' A'' : Cell (SFT S)} {B B' B'' : Cell (SFT T)} {C C' : Cell (SFT U)}
  {D : Cell (SFT V)}
  {u u' : S ⟶ T} {v v' : T ⟶ U} {w : S ⟶ U}

abbrev bare (A : Cell (SFT S)) : Cell Scheme := A.map (SFT.forget S)
abbrev bareMap (f : A ⟶ A') : A.bare ⟶ A'.bare := mapMap _ f

abbrev bch (B : Cell (SFT T)) (u : S ⟶ T) : Cell (SFT S) :=
  B.map (SFT.baseChangeFunctor u)
abbrev bchMap (u : S ⟶ T) (g : B ⟶ B') : B.bch u ⟶ B'.bch u := mapMap _ g

/-- Maps along a map of bases; think: matrices of formal sums of morphisms
over `u`, preserving degree and commuting with differentials. -/
structure Along (A : Cell (SFT S)) (B : Cell (SFT T)) (u : S ⟶ T) where
  hom : A ⟶ B.bch u

def bc (B : Cell (SFT T)) (u : S ⟶ T) : Along (B.bch u) B u := ⟨𝟙 _⟩

@[simp] lemma bc_hom : (B.bc u).hom = 𝟙 _ := rfl

def bchπ (B : Cell (SFT T)) (u : S ⟶ T) : (B.bch u).bare ⟶ B.bare :=
  (B.mapCompIso _ _).inv ≫ B.mapTrans (SFT.bcForget u)

lemma bchπ_spot (B : Cell (SFT T)) (u : S ⟶ T) (i) :
    (B.bchπ u).Spot i i (of ((B.X i).cart u).hom) :=
  ((B.mapCompIso_inv_spot _ _ i).comp (B.mapTrans_spot (SFT.bcForget u) i)).congr (by simp)

@[reassoc] lemma bchπ_naturality (u : S ⟶ T) (g : B ⟶ B') :
    bareMap (bchMap u g) ≫ B'.bchπ u = B.bchπ u ≫ bareMap g := by
  unfold bchπ bareMap bchMap
  rw [Category.assoc, ← mapTrans_naturality, Iso.eq_inv_comp]
  rw [← mapCompIso_naturality_assoc, Iso.hom_inv_id_assoc]

def bchIdIso (A : Cell (SFT S)) : A.bch (𝟙 S) ≅ A :=
  A.mapNatIso (SFT.bcId S) ≪≫ A.mapIdIso

def bchCompIso (C : Cell (SFT U)) (u : S ⟶ T) (v : T ⟶ U) (w : S ⟶ U)
    (e : u ≫ v = w) : (C.bch v).bch u ≅ C.bch w :=
  (C.mapCompIso _ _).symm ≪≫ C.mapNatIso (SFT.bcComp u v w e)

lemma bchIdIso_hom_spot (A : Cell (SFT S)) (i) :
    A.bchIdIso.hom.Spot i i (of (A.X i).baseChangeIdIso.hom) :=
  ((A.mapTrans_spot (SFT.bcId S).hom i).comp (A.mapIdIso_hom_spot i)).congr (by simp)

lemma bchIdIso_inv_spot (A : Cell (SFT S)) (i) :
    A.bchIdIso.inv.Spot i i (of (A.X i).baseChangeIdIso.inv) :=
  ((A.mapIdIso_inv_spot i).comp (A.mapTrans_spot (SFT.bcId S).inv i)).congr (by simp)

lemma bareMap_bchIdIso_hom (A : Cell (SFT S)) :
    bareMap A.bchIdIso.hom = A.bchπ (𝟙 S) := by
  ext i
  exact ((A.bchIdIso_hom_spot i).map (SFT.forget S)).compare
    (A.bchπ_spot (𝟙 S) i) (by simp) _

section
variable (C) (u v w)

lemma bchCompIso_hom_spot (e : u ≫ v = w) (i) :
    (C.bchCompIso u v w e).hom.Spot i i (of ((C.X i).baseChangeCompIso u v w e).hom) :=
  ((C.mapCompIso_inv_spot _ _ i).comp (C.mapTrans_spot (SFT.bcComp u v w e).hom i)).congr
    (by simp)

lemma bchCompIso_inv_spot (e : u ≫ v = w) (i) :
    (C.bchCompIso u v w e).inv.Spot i i (of ((C.X i).baseChangeCompIso u v w e).inv) :=
  ((C.mapTrans_spot (SFT.bcComp u v w e).inv i).comp (C.mapCompIso_hom_spot _ _ i)).congr
    (by simp)

@[reassoc] lemma bareMap_bchCompIso_hom (e : u ≫ v = w) :
    bareMap (C.bchCompIso u v w e).hom ≫ C.bchπ w =
      (C.bch v).bchπ u ≫ C.bchπ v := by
  ext i
  exact (((C.bchCompIso_hom_spot u v w e i).map (SFT.forget S)).comp (C.bchπ_spot w i)).compare
    (((C.bch v).bchπ_spot u i).comp (C.bchπ_spot v i)) (by simp) _

end

namespace Along

@[ext] lemma ext {f g : Along A B u} (h : f.hom = g.hom) : f = g := by
  obtain ⟨_⟩ := f; obtain ⟨_⟩ := g; cases h; rfl

lemma hom_injective : Function.Injective (hom : Along A B u → _) := fun _ _ => ext

def base (f : Along A B u) : A.bare ⟶ B.bare :=
  bareMap f.hom ≫ B.bchπ u

section down
variable {X Y : SFT S} {Z : SFT T}

def downZ (c : SFT.Cart u Y Z) : (X ⟶ℤ Y) →+ (X.X ⟶ℤ Z.X) :=
  FreeAbelianGroup.map (fun f => f.hom ≫ c.hom)

@[simp] lemma downZ_of (c : SFT.Cart u Y Z) (f : X ⟶ Y) :
    downZ c (of f) = of (f.hom ≫ c.hom) :=
  FreeAbelianGroup.map_of_apply _

lemma downZ_eq (c : SFT.Cart u Y Z) (f : X ⟶ℤ Y) :
    downZ c f = ZArrow.comp (ZArrow.mapZ (SFT.forget S) f) (of c.hom) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma downZ_injective (c : SFT.Cart u Y Z) :
    Function.Injective ⇑(downZ (X := X) c) :=
  FreeAbelianGroup.map_injective (fun _ _ => c.hom_ext)

end down

lemma base_f (f : Along A B u) (i j) :
    f.base.f i j = downZ ((B.X j).cart u) (f.hom.f i j) := by
  rw [base, (B.bchπ_spot u j).pre, downZ_eq]
  rfl

lemma base_injective : Function.Injective (base : Along A B u → _) := by
  intro f g h
  ext i j
  apply downZ_injective ((B.X j).cart u)
  rw [← base_f, ← base_f, h]

lemma base_spot {f : Along A B u} {i j a} (h : f.hom.Spot i j a) :
    f.base.Spot i j (downZ ((B.X j).cart u) a) :=
  ((h.map (SFT.forget S)).comp (B.bchπ_spot u j)).congr (downZ_eq _ _).symm

lemma bc_base (B : Cell (SFT T)) (u : S ⟶ T) : (B.bc u).base = B.bchπ u := by
  simp [base]

lemma bc_base_spot (B : Cell (SFT T)) (u : S ⟶ T) (i) :
    (B.bc u).base.Spot i i (of ((B.X i).cart u).hom) := by
  rw [bc_base]
  exact B.bchπ_spot u i

/-! ## Compositions -/

def cast (f : Along A B u) (h : u = u') : Along A B u' := h ▸ f

@[simp] lemma cast_rfl (f : Along A B u) : f.cast rfl = f := rfl

@[simp] lemma cast_base (f : Along A B u) (h : u = u') : (f.cast h).base = f.base := by
  cases h; rfl

def comp' (f : Along A B u) (g : Along B C v) (w : S ⟶ U) (e : u ≫ v = w) :
    Along A C w :=
  ⟨f.hom ≫ bchMap u g.hom ≫ (C.bchCompIso u v w e).hom⟩

lemma comp'_hom (f : Along A B u) (g : Along B C v) (w : S ⟶ U) (e : u ≫ v = w) :
    (f.comp' g w e).hom = f.hom ≫ bchMap u g.hom ≫ (C.bchCompIso u v w e).hom := rfl

@[simp] lemma comp'_base (f : Along A B u) (g : Along B C v) (w : S ⟶ U) (e : u ≫ v = w) :
    (f.comp' g w e).base = f.base ≫ g.base := by
  simp [base, comp'_hom, bareMap_bchCompIso_hom, bchπ_naturality_assoc]

abbrev comp (f : Along A B u) (g : Along B C v) : Along A C (u ≫ v) :=
  f.comp' g _ rfl

lemma cast_comp (f : Along A B u) (g : Along B C v) (e : u ≫ v = w) :
    (f.comp g).cast e = f.comp' g w e := by
  apply base_injective; simp

def lcomp (f : Along A B u) (a : A' ⟶ A) : Along A' B u :=
  ⟨a ≫ f.hom⟩

def rcomp (f : Along A B u) (b : B ⟶ B') : Along A B' u :=
  ⟨f.hom ≫ bchMap u b⟩

@[simp] lemma lcomp_hom (f : Along A B u) (a : A' ⟶ A) :
    (f.lcomp a).hom = a ≫ f.hom := rfl

@[simp] lemma rcomp_hom (f : Along A B u) (b : B ⟶ B') :
    (f.rcomp b).hom = f.hom ≫ bchMap u b := rfl

@[simp] lemma lcomp_base (f : Along A B u) (a : A' ⟶ A) :
    (f.lcomp a).base = bareMap a ≫ f.base := by simp [base]

@[simp] lemma rcomp_base (f : Along A B u) (b : B ⟶ B') :
    (f.rcomp b).base = f.base ≫ bareMap b := by simp [base, bchπ_naturality]

def vert (a : A ⟶ A') : Along A A' (𝟙 S) :=
  ⟨a ≫ A'.bchIdIso.inv⟩

lemma vert_hom (a : A ⟶ A') :
    (vert a).hom = a ≫ A'.bchIdIso.inv := rfl

@[simp] lemma vert_base (a : A ⟶ A') : (vert a).base = bareMap a := by
  simp [base, vert_hom, ← bareMap_bchIdIso_hom, ← mapMap_comp]

def unvert (f : Along A A' (𝟙 S)) : A ⟶ A' :=
  f.hom ≫ A'.bchIdIso.hom

@[simp] lemma vert_unvert (f : Along A A' (𝟙 S)) : vert f.unvert = f := by
  apply ext
  simp [vert_hom, unvert]

@[simp] lemma unvert_vert (a : A ⟶ A') : (vert a).unvert = a := by
  simp [unvert, vert_hom]

lemma vert_injective : Function.Injective (vert : (A ⟶ A') → _) :=
  Function.LeftInverse.injective unvert_vert

@[simp] lemma bareMap_unvert (f : Along A A' (𝟙 S)) : bareMap f.unvert = f.base := by
  rw [← vert_base, vert_unvert]

abbrev id (A : Cell (SFT S)) : Along A A (𝟙 S) := vert (𝟙 A)

end Along

lemma bareMap_injective : Function.Injective (bareMap : (A ⟶ A') → _) := by
  intro f g h
  apply Along.vert_injective
  apply Along.base_injective
  simpa using h

namespace Along

lemma assoc' {z : U ⟶ V} (f : Along A B u) (g : Along B C v) (h : Along C D z)
    (w : S ⟶ U) (p : T ⟶ V) (t : S ⟶ V)
    (e₁ : u ≫ v = w) (e₂ : v ≫ z = p) (e : u ≫ p = t) :
    (f.comp' g w e₁).comp' h t (by rw [← e₁, Category.assoc, e₂, e]) =
      f.comp' (g.comp' h p e₂) t e := by
  apply base_injective; simp

lemma assoc {z : U ⟶ V} (f : Along A B u) (g : Along B C v) (h : Along C D z) :
    (f.comp g).comp' h _ (Category.assoc ..) = f.comp (g.comp h) :=
  assoc' f g h _ _ _ rfl rfl rfl

lemma vert_comp' (a : A' ⟶ A) (f : Along A B u) :
    (vert a).comp' f _ (Category.id_comp _) = f.lcomp a := by
  apply base_injective; simp

lemma comp'_vert (f : Along A B u) (b : B ⟶ B') :
    f.comp' (vert b) _ (Category.comp_id _) = f.rcomp b := by
  apply base_injective; simp

@[simp] lemma lcomp_id (f : Along A B u) : f.lcomp (𝟙 A) = f := by
  apply base_injective; simp

@[simp] lemma rcomp_id (f : Along A B u) : f.rcomp (𝟙 B) = f := by
  apply base_injective; simp

lemma lcomp_lcomp (f : Along A B u) (a : A' ⟶ A) (a' : A'' ⟶ A') :
    (f.lcomp a).lcomp a' = f.lcomp (a' ≫ a) := by
  apply base_injective; simp

lemma rcomp_rcomp (f : Along A B u) (b : B ⟶ B') (b' : B' ⟶ B'') :
    (f.rcomp b).rcomp b' = f.rcomp (b ≫ b') := by
  apply base_injective; simp

lemma lcomp_rcomp (f : Along A B u) (a : A' ⟶ A) (b : B ⟶ B') :
    (f.lcomp a).rcomp b = (f.rcomp b).lcomp a := by
  apply base_injective; simp

lemma lcomp_comp' (f : Along A B u) (a : A' ⟶ A) (g : Along B C v) (w : S ⟶ U)
    (e : u ≫ v = w) : (f.lcomp a).comp' g w e = (f.comp' g w e).lcomp a := by
  apply base_injective; simp

lemma comp'_rcomp (f : Along A B u) (g : Along B C v) (c : C ⟶ C') (w : S ⟶ U)
    (e : u ≫ v = w) : f.comp' (g.rcomp c) w e = (f.comp' g w e).rcomp c := by
  apply base_injective; simp

lemma rcomp_comp' (f : Along A B u) (b : B ⟶ B') (g : Along B' C v) (w : S ⟶ U)
    (e : u ≫ v = w) : (f.rcomp b).comp' g w e = f.comp' (g.lcomp b) w e := by
  apply base_injective; simp

lemma bc_fac (f : Along A B u) : (B.bc u).lcomp f.hom = f := by
  apply ext
  simp

@[reassoc] lemma bc_fac_base (f : Along A B u) :
    bareMap f.hom ≫ (B.bc u).base = f.base := by
  rw [bc_base]
  rfl

lemma bc_naturality (u : S ⟶ T) (b : B ⟶ B') :
    (B'.bc u).lcomp (bchMap u b) = (B.bc u).rcomp b := by
  apply ext; simp

lemma bc_comp' (C : Cell (SFT U)) (u : S ⟶ T) (v : T ⟶ U) (w : S ⟶ U)
    (e : u ≫ v = w) :
    ((C.bch v).bc u).comp' (C.bc v) w e = (C.bc w).lcomp (C.bchCompIso u v w e).hom := by
  apply ext; simp [comp'_hom]

lemma bc_id (A : Cell (SFT S)) : A.bc (𝟙 S) = vert A.bchIdIso.hom := by
  apply ext; simp [vert_hom]

/-! ## Cartesian maps -/

def IsCart (f : Along A B u) : Prop := IsIso f.hom

lemma IsCart.isIso {f : Along A B u} (hf : f.IsCart) : IsIso f.hom := hf

def IsCart.isoBC {f : Along A B u} (hf : f.IsCart) : A ≅ B.bch u :=
  letI := hf.isIso
  asIso f.hom

@[simp] lemma IsCart.isoBC_hom {f : Along A B u} (hf : f.IsCart) : hf.isoBC.hom = f.hom := rfl

@[simp] lemma isCart_vert_iff (a : A ⟶ A') : (vert a).IsCart ↔ IsIso a :=
  isIso_comp_right_iff a A'.bchIdIso.inv

lemma isCart_vert (a : A ⟶ A') [h : IsIso a] : (vert a).IsCart :=
  (isCart_vert_iff a).mpr h

lemma isCart_id (A : Cell (SFT S)) : (id A).IsCart := isCart_vert _

lemma IsCart.isIso_unvert {f : Along A A' (𝟙 S)} (hf : f.IsCart) : IsIso f.unvert := by
  rwa [← isCart_vert_iff, vert_unvert]

end Along

@[simp] lemma isCart_bc (B : Cell (SFT T)) (u : S ⟶ T) : (B.bc u).IsCart :=
  inferInstanceAs (IsIso (𝟙 _))

namespace Along

variable {f : Along A B u} {g : Along B C v}

lemma IsCart.cast (hf : f.IsCart) (e : u = u') : (f.cast e).IsCart := by
  cases e; exact hf

lemma IsCart.isCart_comp'_iff (hg : g.IsCart) (w : S ⟶ U) (e : u ≫ v = w) :
    (f.comp' g w e).IsCart ↔ f.IsCart :=
  letI := hg.isIso
  isIso_comp_right_iff _ _

lemma IsCart.comp' (hf : f.IsCart) (hg : g.IsCart) (w : S ⟶ U) (e : u ≫ v = w) :
    (f.comp' g w e).IsCart :=
  (hg.isCart_comp'_iff w e).mpr hf

lemma IsCart.comp (hf : f.IsCart) (hg : g.IsCart) : (f.comp g).IsCart :=
  hf.comp' hg _ rfl

lemma IsCart.isCart_lcomp_iff (hf : f.IsCart) (a : A' ⟶ A) :
    (f.lcomp a).IsCart ↔ IsIso a :=
  letI := hf.isIso
  isIso_comp_right_iff a f.hom

lemma IsCart.lcomp (hf : f.IsCart) (a : A' ⟶ A) [h : IsIso a] :
    (f.lcomp a).IsCart :=
  (hf.isCart_lcomp_iff a).mpr h

lemma IsCart.rcomp (hf : f.IsCart) (b : B ⟶ B') [IsIso b] :
    (f.rcomp b).IsCart := by
  rw [← comp'_vert]
  exact hf.comp' (isCart_vert _) _ _

lemma IsCart.comp_injective (hg : g.IsCart) (w : S ⟶ U) (e : u ≫ v = w) :
    Function.Injective (fun a : Along A B u => a.comp' g w e) := by
  intro a b h
  have := hg.isIso
  apply ext
  apply (cancel_mono (bchMap u g.hom ≫ (C.bchCompIso u v w e).hom)).mp
  exact congrArg hom h

/-- Cancel a cartesian map. -/
lemma IsCart.hom_ext (hg : g.IsCart) {a b : Along A B u}
    (h : a.base ≫ g.base = b.base ≫ g.base) : a = b := by
  apply hg.comp_injective _ rfl
  exact base_injective (by simpa)

lemma IsCart.hom_ext_vert (hf : f.IsCart) {a b : A' ⟶ A}
    (h : bareMap a ≫ f.base = bareMap b ≫ f.base) : a = b := by
  apply vert_injective
  exact hf.hom_ext (by simpa)

/-- Lift along a cartesian map. -/
def IsCart.lift (hg : g.IsCart) (k : Along A C w) (u : S ⟶ T) (e : u ≫ v = w) :
    Along A B u :=
  ⟨k.hom ≫ (C.bchCompIso u v w e).inv ≫ bchMap u hg.isoBC.inv⟩

@[reassoc (attr := simp)] lemma IsCart.isoBC_inv_hom_id (hf : f.IsCart) :
    hf.isoBC.inv ≫ f.hom = 𝟙 _ :=
  hf.isoBC.inv_hom_id

@[reassoc (attr := simp)] lemma IsCart.isoBC_hom_inv_id (hf : f.IsCart) :
    f.hom ≫ hf.isoBC.inv = 𝟙 _ :=
  hf.isoBC.hom_inv_id

@[simp] lemma IsCart.lift_comp' (hg : g.IsCart) (k : Along A C w) (u : S ⟶ T)
    (e : u ≫ v = w) : (hg.lift k u e).comp' g w e = k := by
  apply ext
  rw [comp'_hom]
  dsimp only [IsCart.lift]
  rw [Category.assoc, Category.assoc, ← Category.assoc (bchMap ..),
    ← mapMap_comp, hg.isoBC_inv_hom_id, mapMap_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)] lemma IsCart.lift_base (hg : g.IsCart) (k : Along A C w)
    (u : S ⟶ T) (e : u ≫ v = w) : (hg.lift k u e).base ≫ g.base = k.base := by
  rw [← comp'_base _ _ w e, hg.lift_comp']

lemma IsCart.isCart_lift (hg : g.IsCart) {k : Along A C w} (hk : k.IsCart)
    (u : S ⟶ T) (e : u ≫ v = w) : (hg.lift k u e).IsCart := by
  rwa [← hg.isCart_comp'_iff _ e, hg.lift_comp']

/-- Lift between two maps over the same map of bases. -/
def IsCart.vertLift (hf : f.IsCart) (a : Along A' B u) : A' ⟶ A :=
  a.hom ≫ hf.isoBC.inv

@[simp] lemma IsCart.lcomp_vertLift (hf : f.IsCart) (a : Along A' B u) :
    f.lcomp (hf.vertLift a) = a := by
  apply ext; simp [IsCart.vertLift]

@[reassoc (attr := simp)] lemma IsCart.vertLift_base (hf : f.IsCart) (a : Along A' B u) :
    bareMap (hf.vertLift a) ≫ f.base = a.base := by
  rw [← lcomp_base, hf.lcomp_vertLift]

lemma IsCart.isIso_vertLift (hf : f.IsCart) {a : Along A' B u} (ha : a.IsCart) :
    IsIso (hf.vertLift a) := by
  rwa [← hf.isCart_lcomp_iff, hf.lcomp_vertLift]

variable {f' : Along A' B u}

/-- Canonical isomorphism between two base changes. -/
def IsCart.iso (hf : f.IsCart) (hf' : f'.IsCart) : A ≅ A' where
  hom := hf'.vertLift f
  inv := hf.vertLift f'
  hom_inv_id := hf.hom_ext_vert (by simp)
  inv_hom_id := hf'.hom_ext_vert (by simp)

lemma IsCart.iso_hom (hf : f.IsCart) (hf' : f'.IsCart) :
    (hf.iso hf').hom = hf'.vertLift f := rfl

lemma IsCart.iso_inv (hf : f.IsCart) (hf' : f'.IsCart) :
    (hf.iso hf').inv = hf.vertLift f' := rfl

@[simp] lemma IsCart.lcomp_iso_hom (hf : f.IsCart) (hf' : f'.IsCart) :
    f'.lcomp (hf.iso hf').hom = f :=
  hf'.lcomp_vertLift f

@[simp] lemma IsCart.lcomp_iso_inv (hf : f.IsCart) (hf' : f'.IsCart) :
    f.lcomp (hf.iso hf').inv = f' :=
  hf.lcomp_vertLift f'

@[reassoc (attr := simp)] lemma IsCart.iso_hom_base (hf : f.IsCart) (hf' : f'.IsCart) :
    bareMap (hf.iso hf').hom ≫ f'.base = f.base :=
  hf'.vertLift_base f

@[reassoc (attr := simp)] lemma IsCart.iso_inv_base (hf : f.IsCart) (hf' : f'.IsCart) :
    bareMap (hf.iso hf').inv ≫ f.base = f'.base :=
  hf.vertLift_base f'

section
variable [IsIso u]

def IsCart.inverse (hf : f.IsCart) : Along B A (inv u) :=
  hf.lift (Along.id B) _ (IsIso.inv_hom_id _)

lemma IsCart.isCart_inverse (hf : f.IsCart) : hf.inverse.IsCart :=
  hf.isCart_lift (isCart_id B) _ _

@[reassoc (attr := simp)] lemma IsCart.inverse_base (hf : f.IsCart) :
    hf.inverse.base ≫ f.base = 𝟙 _ := by
  simp [IsCart.inverse]

lemma IsCart.inverse_comp (hf : f.IsCart) :
    hf.inverse.comp' f _ (IsIso.inv_hom_id _) = Along.id B := by
  apply base_injective; simp

lemma IsCart.comp_inverse (hf : f.IsCart) :
    f.comp' hf.inverse _ (IsIso.hom_inv_id _) = Along.id A := by
  apply hf.hom_ext; simp

@[reassoc (attr := simp)] lemma IsCart.base_inverse (hf : f.IsCart) :
    f.base ≫ hf.inverse.base = 𝟙 _ := by
  rw [← comp'_base _ _ _ (IsIso.hom_inv_id _), hf.comp_inverse]
  simp

lemma IsCart.isIso_base (hf : f.IsCart) : IsIso f.base :=
  ⟨hf.inverse.base, hf.base_inverse, hf.inverse_base⟩

end

/-! ## Squares -/

section
variable {g : Along A' B' u} {a : A ⟶ A'} {b : B ⟶ B'}

/-- The square with verticals `a, b` commutes. -/
def Comm (f : Along A B u) (g : Along A' B' u) (a : A ⟶ A') (b : B ⟶ B') : Prop :=
  g.lcomp a = f.rcomp b

lemma Comm.eq (h : f.Comm g a b) : g.lcomp a = f.rcomp b := h

lemma comm_iff_base :
    f.Comm g a b ↔ bareMap a ≫ g.base = f.base ≫ bareMap b := by
  rw [← lcomp_base, ← rcomp_base, base_injective.eq_iff]
  rfl

@[reassoc] lemma Comm.base (h : f.Comm g a b) : bareMap a ≫ g.base = f.base ≫ bareMap b :=
  comm_iff_base.mp h

lemma comm_iff_hom :
    f.Comm g a b ↔ a ≫ g.hom = f.hom ≫ bchMap u b := by
  rw [← lcomp_hom, ← rcomp_hom, hom_injective.eq_iff]
  rfl

@[reassoc] lemma Comm.hom (h : f.Comm g a b) : a ≫ g.hom = f.hom ≫ bchMap u b :=
  comm_iff_hom.mp h

lemma comm_bc (u : S ⟶ T) (b : B ⟶ B') : (B.bc u).Comm (B'.bc u) (bchMap u b) b :=
  bc_naturality _ _

lemma comm_id (f : Along A B u) : f.Comm f (𝟙 _) (𝟙 _) := by simp [Comm]

lemma comm_refl (a : A ⟶ A') : (id A).Comm (id A') a a := by simp [comm_iff_base]

lemma Comm.comp {g' : Along A'' B'' u} {a' : A' ⟶ A''} {b' : B' ⟶ B''}
    (h : f.Comm g a b) (k : g.Comm g' a' b') : f.Comm g' (a ≫ a') (b ≫ b') := by
  simp [comm_iff_base, k.base, h.base_assoc]

lemma Comm.trans' {p : Along B C v} {q : Along B' C' v} {c : C ⟶ C'}
    (h : f.Comm g a b) (k : p.Comm q b c) (w : S ⟶ U) (e : u ≫ v = w) :
    (f.comp' p w e).Comm (g.comp' q w e) a c := by
  simp [comm_iff_base, h.base_assoc, k.base]

lemma Comm.trans {p : Along B C v} {q : Along B' C' v} {c : C ⟶ C'}
    (h : f.Comm g a b) (k : p.Comm q b c) : (f.comp p).Comm (g.comp q) a c :=
  h.trans' k _ rfl

lemma Comm.cast (h : f.Comm g a b) (e : u = u') : (f.cast e).Comm (g.cast e) a b := by
  cases e; exact h

lemma Comm.unique {a' : A ⟶ A'} (h : f.Comm g a b) (h' : f.Comm g a' b) (hg : g.IsCart) :
    a = a' :=
  hg.hom_ext_vert (h.base.trans h'.base.symm)

lemma Comm.inv {a : A ≅ A'} {b : B ≅ B'} (h : f.Comm g a.hom b.hom) :
    g.Comm f a.inv b.inv := by
  apply comm_iff_base.mpr
  rw [← cancel_mono (bareMap b.hom), Category.assoc, ← h.base,
    ← Category.assoc, Category.assoc g.base]
  simp [← mapMap_comp]

lemma IsCart.comm_vertLift_rcomp (hg : g.IsCart) (f : Along A B u) (b : B ⟶ B') :
    f.Comm g (hg.vertLift (f.rcomp b)) b :=
  hg.lcomp_vertLift _

lemma Comm.isIso (h : f.Comm g a b) (hf : f.IsCart) (hg : g.IsCart) [IsIso b] :
    IsIso a := by
  rw [← hg.isCart_lcomp_iff, h.eq]
  exact hf.rcomp _

end

/-! ## Additive structure -/

instance : Zero (Along A B u) := ⟨⟨0⟩⟩
instance : Add (Along A B u) := ⟨fun a b => ⟨a.hom + b.hom⟩⟩
instance : Neg (Along A B u) := ⟨fun a => ⟨-a.hom⟩⟩
instance : Sub (Along A B u) := ⟨fun a b => ⟨a.hom - b.hom⟩⟩
instance : SMul ℕ (Along A B u) := ⟨fun n a => ⟨n • a.hom⟩⟩
instance : SMul ℤ (Along A B u) := ⟨fun n a => ⟨n • a.hom⟩⟩

instance : AddCommGroup (Along A B u) :=
  Function.Injective.addCommGroup hom hom_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def homAdd : Along A B u →+ (A ⟶ B.bch u) := ⟨⟨hom, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma homAdd_apply (f : Along A B u) : homAdd f = f.hom := rfl

@[simp] lemma zero_hom : (0 : Along A B u).hom = 0 := rfl
@[simp] lemma add_hom (f g : Along A B u) : (f + g).hom = f.hom + g.hom := rfl
@[simp] lemma neg_hom (f : Along A B u) : (-f).hom = -f.hom := rfl
@[simp] lemma sub_hom (f g : Along A B u) : (f - g).hom = f.hom - g.hom := rfl
@[simp] lemma nsmul_hom (n : ℕ) (f : Along A B u) : (n • f).hom = n • f.hom := rfl
@[simp] lemma zsmul_hom (n : ℤ) (f : Along A B u) : (n • f).hom = n • f.hom := rfl

@[simp] lemma sum_hom {ι : Type*} (s : Finset ι) (f : ι → Along A B u) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum homAdd f s

def baseAdd : Along A B u →+ (A.bare ⟶ B.bare) where
  toFun := base
  map_zero' := by simp [base]
  map_add' := by intros; simp [base, Preadditive.add_comp]

@[simp] lemma baseAdd_apply (f : Along A B u) : baseAdd f = f.base := rfl

@[simp] lemma zero_base : (0 : Along A B u).base = 0 := map_zero baseAdd

@[simp] lemma add_base (f g : Along A B u) : (f + g).base = f.base + g.base :=
  map_add baseAdd f g

@[simp] lemma neg_base (f : Along A B u) : (-f).base = -f.base :=
  map_neg baseAdd f

@[simp] lemma sub_base (f g : Along A B u) : (f - g).base = f.base - g.base :=
  map_sub baseAdd f g

@[simp] lemma nsmul_base (n : ℕ) (f : Along A B u) : (n • f).base = n • f.base :=
  map_nsmul baseAdd n f

@[simp] lemma zsmul_base (n : ℤ) (f : Along A B u) : (n • f).base = n • f.base :=
  map_zsmul baseAdd n f

@[simp] lemma sum_base {ι : Type*} (s : Finset ι) (f : ι → Along A B u) :
    (∑ i ∈ s, f i).base = ∑ i ∈ s, (f i).base :=
  map_sum baseAdd f s

end Along
end OAI.NumberTheory.Transcendence.Cell
