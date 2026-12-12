module

public import OAI.NumberTheory.Transcendence.Geo.Along.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.CartNat

/-!
# Constructors

* `SFT.Cart.CommZ`: squares for formal arrows
* `Cell.Along.diag`, `diagCart`: arrows specified termwise
* Characterisation of `Along` via support (`Along.ofBase`)
* `Cell.mapAlong`: arrow induced on cells
* `Cell.cartAlong`: arrow induced by cartesian map of diagrams
* `A.toPost u`: cocartesian lift when `u` is itself SFT
* `Along.change`: base change along a square
* `Along.IsCart.act`: action of a base endomorphism on a cartesian lift

Notes for simp/dsimp with entries: when working with postcomposition,
add to the local attributes suggested in Basic:
```
attribute [local implicit_reducible] SFT.postFunctor
attribute [local simp] SFT.postFunctor_obj'
```
As usual `simp` sees through abbreviations where `rw` may not (e.g.
`rw [mapMap_id]` does not match `bareMap (𝟙 _)`).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_comp_obj OAI.NumberTheory.Transcendence.Cell.functor_id_obj
attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'

universe u v w

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{u}} {X : SFT S} {Y : SFT T}

def liftBC (u : S ⟶ T) (f : X.X ⟶ Y.X) (h : f ≫ Y.π = X.π ≫ u) :
    X ⟶ Y.baseChange u :=
  ⟨(Y.cart u).pb.lift f X.π h, (Y.cart u).pb.lift_snd ..⟩

@[reassoc (attr := simp)] lemma liftBC_hom (u : S ⟶ T) (f : X.X ⟶ Y.X) (h) :
    (liftBC u f h).hom ≫ (Y.cart u).hom = f :=
  (Y.cart u).pb.lift_fst ..

lemma Cart.liftBC_eq {u : S ⟶ T} (c : Cart u X Y) :
    liftBC u c.hom c.over = (c.iso (Y.cart u)).hom :=
  (Y.cart u).hom_ext (by simp)

lemma isIso_liftBC (u : S ⟶ T) (f : X.X ⟶ Y.X) (h : IsPullback f X.π Y.π u) :
    IsIso (liftBC u f h.w) := by
  change IsIso (liftBC u (Cart.mk f h).hom h.w)
  rw [Cart.liftBC_eq]
  infer_instance

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.ZArrow

variable {S : Scheme.{u}} {X Y : SFT S}

abbrev bareZ (f : X ⟶ℤ Y) : X.X ⟶ℤ Y.X :=
  mapZ (SFT.forget S) f

end OAI.NumberTheory.Transcendence.ZArrow

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow

namespace AlgebraicGeometry.SFT.Cart

variable {S T U : Scheme.{u}} {X Y Z : SFT S} {X' Y' Z' : SFT T} {u : S ⟶ T}
  {a : Cart u X X'} {b : Cart u Y Y'} {c : Cart u Z Z'} {f : X ⟶ℤ Y} {f' : X' ⟶ℤ Y'}

def CommZ (a : Cart u X X') (b : Cart u Y Y') (f : X ⟶ℤ Y) (f' : X' ⟶ℤ Y') : Prop :=
  ZArrow.comp (bareZ f) (of b.hom) = ZArrow.comp (of a.hom) (bareZ f')

lemma CommZ.eq (h : a.CommZ b f f') :
    ZArrow.comp (bareZ f) (of b.hom) = ZArrow.comp (of a.hom) (bareZ f') := h

lemma Comm.commZ {g : X ⟶ Y} {g' : X' ⟶ Y'} (h : a.Comm b g g') :
    a.CommZ b (of g) (of g') := by simp [CommZ, h.eq]

lemma CommZ.unique {g : X ⟶ℤ Y} (h : a.CommZ b f f') (k : a.CommZ b g f') : f = g := by
  apply Cell.Along.downZ_injective b
  simpa [Cell.Along.downZ_eq] using h.eq.trans k.eq.symm

lemma commZ_zero (a : Cart u X X') (b : Cart u Y Y') : a.CommZ b 0 0 := by simp [CommZ]

lemma CommZ.neg (h : a.CommZ b f f') : a.CommZ b (-f) (-f') := by simp [CommZ, h.eq]

lemma CommZ.add {g : X ⟶ℤ Y} {g' : X' ⟶ℤ Y'}
    (h : a.CommZ b f f') (k : a.CommZ b g g') : a.CommZ b (f+g) (f'+g') := by
  simp [CommZ, h.eq, k.eq]

lemma CommZ.zsmul (h : a.CommZ b f f') (n : ℤ) : a.CommZ b (n • f) (n • f') := by
  simp [CommZ, h.eq]

lemma commZ_sum {ι : Type*} {F : ι → (X ⟶ℤ Y)} {G : ι → (X' ⟶ℤ Y')} {s : Finset ι}
    (h : ∀ i ∈ s, a.CommZ b (F i) (G i)) :
    a.CommZ b (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  simp only [CommZ, mapZ_sum, sum_comp, comp_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

lemma CommZ.comp {g : Y ⟶ℤ Z} {g' : Y' ⟶ℤ Z'}
    (h : a.CommZ b f f') (k : b.CommZ c g g') :
    a.CommZ c (ZArrow.comp f g) (ZArrow.comp f' g') := by
  simp only [CommZ, mapZ_comp]
  erw [assoc, k.eq, ← assoc, h.eq, assoc]

lemma CommZ.trans {v : T ⟶ U} {X'' Y'' : SFT U} {a' : Cart v X' X''} {b' : Cart v Y' Y''}
    {f'' : X'' ⟶ℤ Y''} (h : a.CommZ b f f') (k : a'.CommZ b' f' f'') :
    (a.comp a').CommZ (b.comp b') f f'' := by
  rw [CommZ, comp_hom, comp_hom, ← of_comp_of, ← of_comp_of]
  rw [← assoc, h.eq, assoc, k.eq, assoc]

lemma CommZ.cast {z : S ⟶ T} (h : a.CommZ b f f') (e : u = z) :
    (a.cast e).CommZ (b.cast e) f f' := h

lemma commZ_baseChange (u : S ⟶ T) (f' : X' ⟶ℤ Y') :
    (X'.cart u).CommZ (Y'.cart u) (mapZ (baseChangeFunctor u) f') f' := by
  induction f' using FreeAbelianGroup.induction_on with
  | zero => rw [mapZ_zero]; exact commZ_zero ..
  | of g => rw [mapZ_of]; exact (comm_baseChange g u).commZ
  | neg _ h => rw [mapZ_neg]; exact h.neg
  | add _ _ h k => rw [mapZ_add]; exact h.add k

lemma commZ_liftMap (a : Cart u X X') (b : Cart u Y Y') (f' : X' ⟶ℤ Y') :
    a.CommZ b (FreeAbelianGroup.map (a.liftMap b) f') f' := by
  induction f' using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact commZ_zero ..
  | of g => rw [FreeAbelianGroup.map_of_apply]; exact (comm_liftMap a b g).commZ
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact h.add k

lemma CommZ.liftMap_eq (h : a.CommZ b f f') :
    FreeAbelianGroup.map (a.liftMap b) f' = f :=
  (commZ_liftMap ..).unique h

end AlgebraicGeometry.SFT.Cart

namespace OAI.NumberTheory.Transcendence.Cell

variable {S T U V : Scheme.{u}}
  {A A' A'' : Cell (SFT S)} {B B' B'' : Cell (SFT T)} {C C' : Cell (SFT U)}
  {D : Cell (SFT V)}
  {u u' : S ⟶ T} {v v' : T ⟶ U} {w : S ⟶ U}

namespace Along

section entries

variable {X Y Z : SFT S} {R : SFT T}

lemma downZ_pre (c : SFT.Cart u Z R) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    downZ c (ZArrow.comp f g) = ZArrow.comp (bareZ f) (downZ c g) := by
  simp [downZ_eq, ZArrow.assoc]

lemma downZ_post {R' : SFT T} (u : S ⟶ T)
    (f : X ⟶ℤ R.baseChange u) (g : R ⟶ℤ R') :
    downZ (R'.cart u) (ZArrow.comp f (mapZ (SFT.baseChangeFunctor u) g)) =
      ZArrow.comp (downZ (R.cart u) f) (bareZ g) := by
  rw [downZ_pre]
  calc
    _ = ZArrow.comp (bareZ f)
          (ZArrow.comp (bareZ (mapZ (SFT.baseChangeFunctor u) g)) (of (R'.cart u).hom)) :=
        congrArg (ZArrow.comp (bareZ f)) (downZ_eq (R'.cart u) _)
    _ = ZArrow.comp (bareZ f) (ZArrow.comp (of (R.cart u).hom) (bareZ g)) :=
      congrArg (ZArrow.comp (bareZ f)) (SFT.Cart.commZ_baseChange u g).eq
    _ = _ := (ZArrow.assoc ..).symm.trans
      (congrArg (fun h => ZArrow.comp h (bareZ g)) (downZ_eq (R.cart u) f).symm)

lemma supported_downZ (c : SFT.Cart u Y R) (f : X ⟶ℤ Y)
    (z : X.X ⟶ R.X) (h : z ∈ (downZ c f).support) : z ≫ R.π = X.π ≫ u := by
  unfold downZ at h
  obtain ⟨g,-,rfl⟩ := FreeAbelianGroup.of_mem_support_map _ _ _ h
  simp

lemma exists_downZ (u : S ⟶ T) (t : X.X ⟶ℤ R.X)
    (h : ∀ z ∈ t.support, z ≫ R.π = X.π ≫ u) :
    ∃ f, downZ (R.cart u) f = t :=
  (FreeAbelianGroup.mem_range_map ..).mpr fun z hz =>
    ⟨SFT.liftBC u z (h z hz), SFT.liftBC_hom ..⟩

end entries

lemma supported (f : Along A B u) (i j) :
    ∀ z ∈ (f.base.f i j).support, z ≫ (B.X j).π = (A.X i).π ≫ u := by
  rw [base_f]
  exact supported_downZ _ _

lemma exists_base (u : S ⟶ T) (t : A.bare ⟶ B.bare)
    (h : ∀ i j, ∀ z ∈ (t.f i j).support, z ≫ (B.X j).π = (A.X i).π ≫ u) :
    ∃ f : Along A B u, f.base = t := by
  choose p hp using fun (i : A.ι) (j : B.ι) =>
    exists_downZ u (X := A.X i) (R := B.X j) (t.f i j) (h i j)
  let g : A ⟶ B.bch u :=
    { f := p
      f_deg := by
        intro i j hij
        apply downZ_injective ((B.X j).cart u)
        erw [hp, t.f_deg i j hij, map_zero]
      comm := by
        intro i k
        apply downZ_injective ((B.X k).cart u)
        simp only [map_sum, map_d, downZ_post, hp]
        simp only [downZ_pre, hp]
        exact t.comm i k }
  refine ⟨⟨g⟩, Hom.ext fun i j => ?_⟩
  rw [base_f]
  exact hp i j

def ofBase (u : S ⟶ T) (t : A.bare ⟶ B.bare)
    (h : ∀ i j, ∀ z ∈ (t.f i j).support, z ≫ (B.X j).π = (A.X i).π ≫ u) :
    Along A B u :=
  (exists_base u t h).choose

@[simp] lemma ofBase_base (u : S ⟶ T) (t : A.bare ⟶ B.bare) (h) :
    (ofBase u t h).base = t := (exists_base u t h).choose_spec

/-! ## Termwise diagonal -/

section

variable (u) (e : A.ι ≃ B.ι) (f : ∀ i, (A.X i).X ⟶ (B.X (e i)).X)
  (deg : ∀ i, A.deg i = B.deg (e i))
  (over : ∀ i, f i ≫ (B.X (e i)).π = (A.X i).π ≫ u)
  (comm : ∀ i j, ZArrow.comp (bareZ (A.d i j)) (of (f j)) =
    ZArrow.comp (of (f i)) (bareZ (B.d (e i) (e j))))

include comm in
lemma diag_comm (i j) :
    ZArrow.comp (of (SFT.liftBC u (f i) (over i))) ((B.bch u).d (e i) (e j)) =
      ZArrow.comp (A.d i j) (of (SFT.liftBC u (f j) (over j))) := by
  apply downZ_injective ((B.X (e j)).cart u)
  erw [map_d, downZ_post, downZ_pre]
  simp [comm]

def diag : Along A B u :=
  ⟨Cell.diag e (fun i => of (SFT.liftBC u (f i) (over i))) deg (diag_comm u e f over comm)⟩

lemma diag_hom_spot (i) :
    (diag u e f deg over comm).hom.Spot i (e i) (of (SFT.liftBC u (f i) (over i))) := by
  dsimp only [diag]
  exact Cell.diag_spot ..

lemma diag_base_spot (i) : (diag u e f deg over comm).base.Spot i (e i) (of (f i)) := by
  simpa using base_spot (diag_hom_spot u e f deg over comm i)

lemma isCart_diag (pb : ∀ i, IsPullback (f i) (A.X i).π (B.X (e i)).π u) :
    (diag u e f deg over comm).IsCart := by
  let g (i) := SFT.liftBC u (f i) (over i)
  have hg (i) : IsIso (g i) := SFT.isIso_liftBC _ _ (pb i)
  let g' (i) := @inv _ _ _ _ (g i) (hg i)
  exact (diagIso (B := B.bch u) e (fun i => of (g i)) (fun i => of (g' i)) deg
    (diag_comm u e f over comm)
    (fun i => (ZArrow.of_comp_of _ _).trans (congrArg of (@IsIso.hom_inv_id _ _ _ _ _ (hg i))))
    (fun i => (ZArrow.of_comp_of _ _).trans (congrArg of (@IsIso.inv_hom_id _ _ _ _ _ (hg i))))).isIso_hom

end

section
variable (e : A.ι ≃ B.ι) (c : ∀ i, SFT.Cart u (A.X i) (B.X (e i)))
  (deg : ∀ i, A.deg i = B.deg (e i))
  (comm : ∀ i j, (c i).CommZ (c j) (A.d i j) (B.d (e i) (e j)))

def diagCart : Along A B u :=
  diag u e (fun i => (c i).hom) deg (fun i => (c i).over) comm

lemma diagCart_base_spot (i) :
    (diagCart e c deg comm).base.Spot i (e i) (of (c i).hom) :=
  diag_base_spot u e _ deg (fun i => (c i).over) comm i

lemma diagCart_hom_spot (i) :
    (diagCart e c deg comm).hom.Spot i (e i) (of ((c i).iso ((B.X (e i)).cart u)).hom) :=
  (diag_hom_spot u e _ deg (fun i => (c i).over) comm i).congr
    (congrArg of (c i).liftBC_eq)

lemma isCart_diagCart : (diagCart e c deg comm).IsCart :=
  isCart_diag u e _ deg (fun i => (c i).over) comm (fun i => (c i).pb)

end

lemma comm_iff_commZ {f : Along A B u} {g : Along A' B' u}
    {e : A.ι ≃ B.ι} {c : ∀ i, SFT.Cart u (A.X i) (B.X (e i))}
    {e' : A'.ι ≃ B'.ι} {c' : ∀ i, SFT.Cart u (A'.X i) (B'.X (e' i))}
    (hf : ∀ i, f.base.Spot i (e i) (of (c i).hom))
    (hg : ∀ i, g.base.Spot i (e' i) (of (c' i).hom))
    (a : A ⟶ A') (b : B ⟶ B') :
    f.Comm g a b ↔ ∀ i j, (c i).CommZ (c' j) (a.f i j) (b.f (e i) (e' j)) := by
  rw [comm_iff_base]
  constructor
  · intro h i j
    have := congrArg (fun r : A.bare ⟶ B'.bare => r.f i (e' j)) h
    rw [(hg j).pre, (hf i).post] at this
    exact this
  · intro h
    ext i k
    obtain ⟨j,rfl⟩ := e'.surjective k
    rw [(hg j).pre, (hf i).post]
    exact h i j

end Along

/-! ## Maps of diagrams -/

section
variable {J : Type w} [Category.{v} J]
  {F F' : J ⥤ SFT S} {G G' : J ⥤ SFT T} {H : J ⥤ SFT U} (M N : Cell J)

section
variable (τ : F ⟶ G ⋙ SFT.baseChangeFunctor u)

def mapAlong : Along (M.map F) (M.map G) u :=
  ⟨M.mapTrans τ ≫ (M.mapCompIso _ _).hom⟩

lemma mapAlong_hom :
    (M.mapAlong τ).hom = M.mapTrans τ ≫ (M.mapCompIso _ _).hom := rfl

lemma mapAlong_hom_spot (i) :
    (M.mapAlong τ).hom.Spot i i (of (τ.app (M.X i))) :=
  ((M.mapTrans_spot τ i).comp (M.mapCompIso_hom_spot _ _ i)).congr (by simp)

lemma mapAlong_base_spot (i) :
    (M.mapAlong τ).base.Spot i i
      (of ((τ.app (M.X i)).hom ≫ ((G.obj (M.X i)).cart u).hom)) := by
  simpa using Along.base_spot (M.mapAlong_hom_spot τ i)

lemma isCart_mapAlong [IsIso τ] : (M.mapAlong τ).IsCart := by
  rw [Along.IsCart, mapAlong_hom]
  infer_instance

lemma comm_mapAlong {M N : Cell J} (a : M ⟶ N) :
    (M.mapAlong τ).Comm (N.mapAlong τ) (mapMap F a) (mapMap G a) := by
  rw [Along.comm_iff_hom, mapAlong_hom, mapAlong_hom, Category.assoc,
    mapTrans_naturality_assoc, mapCompIso_naturality]

end

variable (c : SFT.CartNat u F G)

def cartAlong : Along (M.map F) (M.map G) u :=
  M.mapAlong (G := G) (c.iso (SFT.cartNat G u)).hom

lemma isCart_cartAlong : (M.cartAlong c).IsCart :=
  M.isCart_mapAlong (G := G) (c.iso (SFT.cartNat G u)).hom

lemma cartAlong_hom_spot (i) :
    (M.cartAlong c).hom.Spot i i
      (of ((c.app (M.X i)).iso ((G.obj (M.X i)).cart u)).hom) :=
  M.mapAlong_hom_spot (G := G) (c.iso (SFT.cartNat G u)).hom i

lemma cartAlong_base_spot (i) :
    (M.cartAlong c).base.Spot i i (of (c.app (M.X i)).hom) := by
  simpa using Along.base_spot (M.cartAlong_hom_spot c i)

lemma comm_cartAlong {M N : Cell J} (a : M ⟶ N) :
    (M.cartAlong c).Comm (N.cartAlong c) (mapMap F a) (mapMap G a) :=
  comm_mapAlong (c.iso (SFT.cartNat G u)).hom a

lemma cartAlong_comp (c' : SFT.CartNat v G H) :
    M.cartAlong (c.comp c') = (M.cartAlong c).comp (M.cartAlong c') := by
  apply Along.base_injective
  rw [Along.comp'_base]
  ext i
  exact (M.cartAlong_base_spot (c.comp c') i).compare
    ((M.cartAlong_base_spot c i).comp (M.cartAlong_base_spot c' i)) (by simp) _

lemma cartAlong_id (F : J ⥤ SFT S) :
    M.cartAlong (SFT.CartNat.id F) = Along.id (M.map F) := by
  apply Along.base_injective
  rw [Along.vert_base, bareMap, mapMap_id]
  ext i
  exact (M.cartAlong_base_spot (SFT.CartNat.id F) i).compare
    (Hom.Spot.id _) (by simp) _

lemma cartAlong_cast (e : u = u') :
    M.cartAlong (c.cast e) = (M.cartAlong c).cast e := by cases e; rfl

lemma comm_cartAlong_mapTrans (c' : SFT.CartNat u F' G') (a : F ⟶ F') (b : G ⟶ G')
    (h : ∀ j, (c.app j).Comm (c'.app j) (a.app j) (b.app j)) :
    (M.cartAlong c).Comm (M.cartAlong c') (M.mapTrans a) (M.mapTrans b) := by
  apply Along.comm_iff_base.mpr
  ext i
  exact (((M.mapTrans_spot a i).map _).comp (M.cartAlong_base_spot c' i)).compare
    ((M.cartAlong_base_spot c i).comp ((M.mapTrans_spot b i).map _)) (by simp [(h _).eq]) _

lemma cartAlong_cartNat (G : J ⥤ SFT T) (u : S ⟶ T) :
    M.cartAlong (SFT.cartNat G u) =
      ((M.map G).bc u).lcomp (M.mapCompIso G (SFT.baseChangeFunctor u)).hom := by
  apply Along.base_injective
  rw [Along.lcomp_base]
  ext i
  exact (M.cartAlong_base_spot (SFT.cartNat G u) i).compare
    (((M.mapCompIso_hom_spot G (SFT.baseChangeFunctor u) i).map (SFT.forget S)).comp
      (Along.bc_base_spot (M.map G) u i)) (by simp) _

end

end OAI.NumberTheory.Transcendence.Cell

/-! ## Postcomposition -/

attribute [local implicit_reducible] SFT.postFunctor

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{u}} (u : S ⟶ T) [IsSFT u]

lemma postFunctor_obj' (X : SFT S) : (postFunctor u).obj X = X.post u := rfl

attribute [local simp] postFunctor_obj'

def postUnit : 𝟭 (SFT S) ⟶ postFunctor u ⋙ baseChangeFunctor u where
  app X := liftBC u (𝟙 X.X) (Category.id_comp _)
  naturality X Y f := by
    apply ((Y.post u).cart u).hom_ext
    simp

@[reassoc (attr := simp)] lemma postUnit_hom (X : SFT S) :
    ((postUnit u).app X).hom ≫ ((X.post u).cart u).hom = 𝟙 _ :=
  liftBC_hom ..

end AlgebraicGeometry.SFT

attribute [local simp] SFT.postFunctor_obj'

namespace OAI.NumberTheory.Transcendence.Cell

variable {S T U V : Scheme.{u}}
  {A A' A'' : Cell (SFT S)} {B B' B'' : Cell (SFT T)} {C C' : Cell (SFT U)}
  {D : Cell (SFT V)}
  {u u' : S ⟶ T} {v v' : T ⟶ U} {w : S ⟶ U}

section
variable (u) [IsSFT u]

abbrev post (A : Cell (SFT S)) (u : S ⟶ T) [IsSFT u] : Cell (SFT T) :=
  A.map (SFT.postFunctor u)

abbrev postMap (a : A ⟶ A') : A.post u ⟶ A'.post u := mapMap _ a

end

def toPost (A : Cell (SFT S)) (u : S ⟶ T) [IsSFT u] : Along A (A.post u) u :=
  (A.mapAlong (SFT.postUnit u)).lcomp A.mapIdIso.inv

section
-- explicit A,u
variable (A u) [IsSFT u]

lemma toPost_hom_spot (i) :
    (A.toPost u).hom.Spot i i (of ((SFT.postUnit u).app (A.X i))) :=
  ((A.mapIdIso_inv_spot i).comp (A.mapAlong_hom_spot (SFT.postUnit u) i)).congr (by simp)

lemma toPost_base_spot (i) :
    (A.toPost u).base.Spot i i (of (𝟙 (A.X i).X)) := by
  simpa using Along.base_spot (A.toPost_hom_spot u i)

lemma toPost_base :
    (A.toPost u).base = (A.mapCompIso (SFT.postFunctor u) (SFT.forget T)).hom := by
  ext i
  exact (A.toPost_base_spot u i).compare
    (A.mapCompIso_hom_spot (SFT.postFunctor u) (SFT.forget T) i) rfl _

instance : IsIso (A.toPost u).base :=
  (A.toPost_base u).symm ▸ (A.mapCompIso (SFT.postFunctor u) (SFT.forget T)).isIso_hom

lemma toPost_inv_spot (i) :
    (inv (A.toPost u).base).Spot i i (of (𝟙 (A.X i).X)) :=
  Hom.Spot.inverse (e := asIso (A.toPost u).base) (A.toPost_base_spot u i) _ (by simp) (by simp)

lemma comm_toPost {A : Cell (SFT S)} (a : A ⟶ A') :
    (A.toPost u).Comm (A'.toPost u) a (postMap u a) := by
  apply Along.comm_iff_base.mpr
  rw [toPost_base, toPost_base]
  exact mapCompIso_naturality (SFT.postFunctor u) (SFT.forget T) a

lemma isCart_toPost [Mono u] : (A.toPost u).IsCart := by
  have (X : SFT S) : IsIso ((SFT.postUnit u).app X) := by
    apply SFT.isIso_liftBC u
    let := IsIso.id X.X
    exact .of_horiz_isIso_mono ⟨Category.id_comp _⟩
  have : IsIso (SFT.postUnit u) := NatIso.isIso_of_isIso_app _
  exact (A.isCart_mapAlong (SFT.postUnit u)).lcomp A.mapIdIso.inv

end

namespace Along

/-- Factor through the cocartesian lift. -/
def descPost (f : Along A C w) (u : S ⟶ T) [IsSFT u] (v : T ⟶ U) (e : u ≫ v = w) :
    Along (A.post u) C v :=
  ofBase v (inv (A.toPost u).base ≫ f.base) (by
    intro i j
    rw [(A.toPost_inv_spot u i).post]
    simp only [map_ι, map_X, SFT.forget_obj', SFT.postFunctor_obj', SFT.post_X, id_comp]
    intro z hz
    rw [f.supported i j z hz, ← e]
    simp)

lemma descPost_base (f : Along A C w) (u : S ⟶ T) [IsSFT u] (v : T ⟶ U)
    (e : u ≫ v = w) :
    (f.descPost u v e).base = inv (A.toPost u).base ≫ f.base := by
  simp [descPost]

@[reassoc (attr := simp)] lemma descPost_fac_base (f : Along A C w) (u : S ⟶ T) [IsSFT u]
    (v : T ⟶ U) (e : u ≫ v = w) :
    (A.toPost u).base ≫ (f.descPost u v e).base = f.base := by simp [descPost_base]

lemma descPost_fac (f : Along A C w) (u : S ⟶ T) [IsSFT u] (v : T ⟶ U)
    (e : u ≫ v = w) : (A.toPost u).comp' (f.descPost u v e) w e = f := by
  apply base_injective; simp

section
variable [IsSFT u]

def vertDesc (f : Along A B u) : A.post u ⟶ B :=
  (f.descPost u (𝟙 T) (Category.comp_id u)).unvert

@[reassoc (attr := simp)] lemma vertDesc_base (f : Along A B u) :
    (A.toPost u).base ≫ bareMap f.vertDesc = f.base := by simp [vertDesc]

@[simp] lemma vertDesc_fac (f : Along A B u) : (A.toPost u).rcomp f.vertDesc = f := by
  apply base_injective; simp

lemma vertDesc_unique (f : Along A B u) (b : A.post u ⟶ B)
    (h : (A.toPost u).base ≫ bareMap b = f.base) : b = f.vertDesc :=
  bareMap_injective <| (cancel_epi (A.toPost u).base).mp (by simp [h])

@[simp] lemma vertDesc_toPost_rcomp (b : A.post u ⟶ B) :
    ((A.toPost u).rcomp b).vertDesc = b :=
  (vertDesc_unique _ _ (by simp)).symm

end

/-! ## Base change and postcomposition -/

section
variable (i : S ⟶ T) (k : U ⟶ V) (z : T ⟶ V) [IsSFT i] [IsSFT k]

def post (e : w ≫ k = i ≫ z) (f : Along A C w) :
    Along (A.post i) (C.post k) z :=
  (f.comp (C.toPost k)).descPost i z e.symm

@[reassoc (attr := simp)] lemma post_fac_base (e : w ≫ k = i ≫ z) (f : Along A C w) :
    (A.toPost i).base ≫ (f.post i k z e).base = f.base ≫ (C.toPost k).base := by
  simp [post]

lemma post_fac (e : w ≫ k = i ≫ z) (f : Along A C w) :
    (A.toPost i).comp (f.post i k z e) = f.comp' (C.toPost k) _ e := by
  apply base_injective; simp

lemma post_lcomp (e : w ≫ k = i ≫ z) (f : Along A C w) (a : A' ⟶ A) :
    (f.lcomp a).post i k z e = (f.post i k z e).lcomp (postMap i a) := by
  apply base_injective
  apply (cancel_epi (A'.toPost i).base).mp
  simp [← (comm_toPost i a).base_assoc]

lemma post_rcomp (e : w ≫ k = i ≫ z) (f : Along A C w) (c : C ⟶ C') :
    (f.rcomp c).post i k z e = (f.post i k z e).rcomp (postMap k c) := by
  apply base_injective
  apply (cancel_epi (A.toPost i).base).mp
  simp [(comm_toPost k c).base]

lemma Comm.post {f : Along A C w} {g : Along A' C' w} {a : A ⟶ A'} {b : C ⟶ C'}
    (e : w ≫ k = i ≫ z) (h : f.Comm g a b) :
    (f.post i k z e).Comm (g.post i k z e) (postMap i a) (postMap k b) := by
  rw [Comm, ← post_lcomp, ← post_rcomp, h.eq]

lemma post_base_f (e : w ≫ k = i ≫ z) (f : Along A C w) (a c) :
    (f.post i k z e).base.f a c = f.base.f a c := by
  have h := post_fac_base i k z e f
  have := congrArg (fun r : A.bare ⟶ (C.post k).bare => r.f a c) h
  rw [(A.toPost_base_spot i a).post, (C.toPost_base_spot k c).pre] at this
  simpa

lemma post_base_spot (e : w ≫ k = i ≫ z) {f : Along A C w} {a c x}
    (h : f.base.Spot a c x) : (f.post i k z e).base.Spot a c x := by
  refine ⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩ <;> rw [post_base_f]
  · exact h.eq
  · exact h.off _ hj
  · exact h.off' _ hj

end

lemma isCart_of_spot (f : Along A B u) (e : A.ι ≃ B.ι)
    (deg : ∀ i, A.deg i = B.deg (e i))
    (c : ∀ i, SFT.Cart u (A.X i) (B.X (e i)))
    (h : ∀ i, f.base.Spot i (e i) (of (c i).hom)) :
    f.IsCart := by
  have comm (i j) : (c i).CommZ (c j) (A.d i j) (B.d (e i) (e j)) := by
    have k := f.base.comm i (e j)
    erw [Fintype.sum_eq_single (e i) (fun k hk => by rw [(h i).off _ hk, zero_comp]),
      Fintype.sum_eq_single j (fun k hk => by rw [(h j).off' _ hk, comp_zero]),
      (h i).eq, (h j).eq] at k
    exact k.symm
  have hf : f = diagCart e c deg comm := by
    apply base_injective
    ext i
    exact (h i).compare (diagCart_base_spot e c deg comm i) rfl _
  rw [hf]
  exact isCart_diagCart e c deg comm

/-- Base change for postcomposition. -/
lemma IsCart.post {f : Along A C w} {i : S ⟶ T} {k : U ⟶ V} {z : T ⟶ V}
    [IsSFT i] [IsSFT k] (hf : f.IsCart) (pb : IsPullback w i k z) :
    (f.post i k z pb.w).IsCart := by
  rw [← bc_fac f, post_lcomp]
  have := hf.isIso
  refine IsCart.lcomp ?_ _
  let c (a : C.ι) : SFT.Cart z (((C.X a).baseChange w).post i) ((C.X a).post k) :=
    ⟨_, ((C.X a).cart w).pb.paste_vert pb⟩
  refine isCart_of_spot _ (Equiv.refl _) (fun _ => rfl) c (fun a => ?_)
  exact post_base_spot i k z pb.w (bc_base_spot C w a)

end Along

def postIdIso (A : Cell (SFT S)) : A.post (𝟙 S) ≅ A where
  hom := (Along.id A).vertDesc
  inv := (A.toPost (𝟙 S)).unvert
  hom_inv_id := by
    apply bareMap_injective
    apply (cancel_epi (A.toPost (𝟙 S)).base).mp
    simp
  inv_hom_id := by apply bareMap_injective; simp

lemma postIdIso_inv (A : Cell (SFT S)) :
    Along.vert A.postIdIso.inv = A.toPost (𝟙 S) :=
  Along.vert_unvert _

lemma postIdIso_hom (A : Cell (SFT S)) :
    (A.toPost (𝟙 S)).rcomp A.postIdIso.hom = Along.id A :=
  (Along.id A).vertDesc_fac

section
variable (A u v w) [IsSFT u] [IsSFT v] [IsSFT w]

def postCompIso (e : u ≫ v = w) : (A.post u).post v ≅ A.post w where
  hom := ((A.toPost w).descPost u v e).vertDesc
  inv := ((A.toPost u).comp' ((A.post u).toPost v) w e).vertDesc
  hom_inv_id := by
    apply bareMap_injective
    apply (cancel_epi ((A.post u).toPost v).base).mp
    apply (cancel_epi (A.toPost u).base).mp
    simp
  inv_hom_id := by
    apply bareMap_injective
    apply (cancel_epi (A.toPost w).base).mp
    simp

@[reassoc (attr := simp)] lemma postCompIso_hom_base (e : u ≫ v = w) :
    (A.toPost u).base ≫ ((A.post u).toPost v).base ≫ bareMap (A.postCompIso u v w e).hom =
      (A.toPost w).base := by simp [postCompIso]

@[reassoc (attr := simp)] lemma postCompIso_inv_base (e : u ≫ v = w) :
    (A.toPost w).base ≫ bareMap (A.postCompIso u v w e).inv =
      (A.toPost u).base ≫ ((A.post u).toPost v).base := by simp [postCompIso]

lemma postCompIso_hom (e : u ≫ v = w) :
    ((A.toPost u).comp' ((A.post u).toPost v) w e).rcomp (A.postCompIso u v w e).hom =
      A.toPost w := by
  apply Along.base_injective; simp

lemma postCompIso_inv (e : u ≫ v = w) :
    (A.toPost w).rcomp (A.postCompIso u v w e).inv =
      (A.toPost u).comp' ((A.post u).toPost v) w e := by
  apply Along.base_injective; simp

end

/-! ## Base-changing a map -/

namespace Along

section

variable (i : U ⟶ S) (j : V ⟶ T) (z : U ⟶ V)

/-- Base change along a square. -/
def change (f : Along A B u) (i : U ⟶ S) (j : V ⟶ T) (z : U ⟶ V)
    (e : i ≫ u = z ≫ j) : Along (A.bch i) (B.bch j) z :=
  (B.isCart_bc j).lift ((A.bc i).comp f) z e.symm

@[reassoc (attr := simp)] lemma change_base (f : Along A B u) (e : i ≫ u = z ≫ j) :
    (f.change i j z e).base ≫ (B.bc j).base = (A.bc i).base ≫ f.base := by
  simp [change]

lemma change_fac (f : Along A B u) (e : i ≫ u = z ≫ j) :
    (f.change i j z e).comp' (B.bc j) _ e.symm = (A.bc i).comp f := by
  apply base_injective; simp

lemma IsCart.change {f : Along A B u} (hf : f.IsCart) (e : i ≫ u = z ≫ j) :
    (f.change i j z e).IsCart :=
  (B.isCart_bc j).isCart_lift ((A.isCart_bc i).comp hf) _ _

lemma change_lcomp (f : Along A B u) (a : A' ⟶ A) (e : i ≫ u = z ≫ j) :
    (f.lcomp a).change i j z e = (f.change i j z e).lcomp (bchMap i a) := by
  apply (B.isCart_bc j).hom_ext
  simp [(comm_bc i a).base_assoc]

lemma change_rcomp (f : Along A B u) (b : B ⟶ B') (e : i ≫ u = z ≫ j) :
    (f.rcomp b).change i j z e = (f.change i j z e).rcomp (bchMap j b) := by
  apply (B'.isCart_bc j).hom_ext
  simp [(comm_bc j b).base]

lemma Comm.change {f : Along A B u} {g : Along A' B' u} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : f.Comm g a b) (e : i ≫ u = z ≫ j) :
    (f.change i j z e).Comm (g.change i j z e) (bchMap i a) (bchMap j b) := by
  rw [Comm, ← change_lcomp, ← change_rcomp, h.eq]

end

lemma change_comp {S' T' U' : Scheme.{u}} (i : S' ⟶ S) (j : T' ⟶ T) (k : U' ⟶ U)
    (x : S' ⟶ T') (y : T' ⟶ U') (e : i ≫ u = x ≫ j) (d : j ≫ v = y ≫ k)
    (f : Along A B u) (g : Along B C v) :
    (f.comp g).change i k (x ≫ y) (by rw [← Category.assoc, e]; simp [d]) =
      (f.change i j x e).comp (g.change j k y d) := by
  apply (C.isCart_bc k).hom_ext; simp

lemma change_vert (a : A ⟶ A') (i : T ⟶ S) :
    (vert a).change i i (𝟙 _) (by simp) = vert (bchMap i a) := by
  apply (A'.isCart_bc i).hom_ext
  simp [(comm_bc i a).base]

variable {f : Along A B u}

/-- Action of a base endomorphism on a cartesian lift. -/
def IsCart.act (hf : f.IsCart) (σ : S ⟶ S) (h : σ ≫ u = u) : Along A A σ :=
  hf.lift f σ h

@[reassoc (attr := simp)] lemma IsCart.act_base (hf : f.IsCart) (σ : S ⟶ S) (h : σ ≫ u = u) :
    (hf.act σ h).base ≫ f.base = f.base :=
  hf.lift_base f σ h

lemma IsCart.act_fac (hf : f.IsCart) (σ : S ⟶ S) (h : σ ≫ u = u) :
    (hf.act σ h).comp' f _ h = f :=
  hf.lift_comp' f σ h

lemma IsCart.isCart_act (hf : f.IsCart) (σ : S ⟶ S) (h : σ ≫ u = u) :
    (hf.act σ h).IsCart :=
  hf.isCart_lift hf σ h

lemma IsCart.act_id (hf : f.IsCart) : hf.act (𝟙 S) (Category.id_comp _) = Along.id A :=
  hf.hom_ext (by simp)

lemma IsCart.act_comp' (hf : f.IsCart) {σ τ ρ : S ⟶ S} (h : σ ≫ u = u) (k : τ ≫ u = u)
    (e : σ ≫ τ = ρ) :
    (hf.act σ h).comp' (hf.act τ k) ρ e = hf.act ρ (by rw [← e, Category.assoc, k, h]) :=
  hf.hom_ext (by simp)

lemma Comm.act {g : Along A' B' u} {a : A ⟶ A'} {b : B ⟶ B'}
    (k : f.Comm g a b) (hf : f.IsCart) (hg : g.IsCart) (σ : S ⟶ S) (h : σ ≫ u = u) :
    (hf.act σ h).Comm (hg.act σ h) a a := by
  apply hg.hom_ext
  simp [k.base]

end Along
end OAI.NumberTheory.Transcendence.Cell
