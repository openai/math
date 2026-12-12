module

public import OAI.NumberTheory.Transcendence.Geo.Along.An
public import OAI.NumberTheory.Transcendence.Lefschetz.Along
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Betti pullback of cells across bases

Given `f : Along A B u`, and compatible points (`h : u.pt s = t`),
`f.pullB R i h` maps `B.HB t R i` to `A.HB s R i`, using the base change
homeomorphism on analytic fibers.

* `IsCart.bijective_pullB`, `IsCart.pullBEquiv`.
* `pullB_comp'`, `pullB_comp`, `pullB_vert`, `Comm.pullB`.
* `singleB_pullB`, `pairB_pullB`, cartesian versions.
* `shiftB_pullB`, `δB_pullB`, `postS_pullB`.
* `mapS_pullB_cartAlong`, `pullB_toPost`.

Also SFT-level coherence of `anBC`. For external product compatibility
see `Geo.Along.Cross`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

attribute [local implicit_reducible] SFT.baseChangeFunctor SFT.postFunctor

namespace AlgebraicGeometry.SFT

variable {S T U : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ} {p : U.pt ℂ}
  {u u' : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
variable {X X' : SFT S} {Y Y' : SFT T}

section
variable (u) (h : u.pt s = t)

/-- Analytic continuous map given an arrow over `u` and compatible points. -/
def anAlong (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) : C(X.pt s, Y.pt t) :=
  ⟨f.anSq u hf h, f.continuous_anSq u hf h⟩

lemma anAlong_apply_val (f : X.X ⟶ Y.X) (hf) (x) :
    (anAlong u h f hf x).val = f.pt x.val := rfl

lemma anAlong_square
    {a : X ⟶ X'} {b : Y ⟶ Y'}
    {f : X.X ⟶ Y.X} {g : X'.X ⟶ Y'.X}
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (hc : a.hom ≫ g = f ≫ b.hom) :
    (anAlong u h g hg).comp (a.an s) = (b.an t).comp (anAlong u h f hf) := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change g.pt (a.hom.pt x.val) = b.hom.pt (f.pt x.val)
  rw [← Scheme.pt.pt_comp, hc, Scheme.pt.pt_comp]
end

/-- The bundled forward map of `Cart.ptHomeo`. -/
abbrev Cart.an (c : Cart u X Y) (h : u.pt s = t) : C(X.pt s, Y.pt t) :=
  anAlong u h c.hom c.over

lemma Cart.an_apply (c : Cart u X Y) (h : u.pt s = t) (x) :
    c.an h x = c.ptHomeo h x := rfl

lemma Cart.isHomeomorph_an (c : Cart u X Y) (h : u.pt s = t) :
    IsHomeomorph (c.an h) :=
  (c.ptHomeo h).isHomeomorph

lemma Cart.Comm.an {c : Cart u X Y} {c' : Cart u X' Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (hc : c.Comm c' a b) (h : u.pt s = t) :
    (c'.an h).comp (a.an s) = (b.an t).comp (c.an h) :=
  anAlong_square u h _ _ hc.eq

lemma anBC_app_hom (h : u.pt s = t) (Y : SFT T) :
    ((anBC u h).app Y).hom = (Y.cart u).an h := rfl

lemma anBC_app_id (s : S.pt ℂ) (X : SFT S) :
    (anBC (𝟙 S) (Scheme.pt.pt_id s)).app X =
      (anFunctor s).map X.baseChangeIdIso.hom := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  change (X.cart (𝟙 S)).hom.pt x.val = X.baseChangeIdIso.hom.hom.pt x.val
  rw [baseChangeIdIso_hom]

@[reassoc] lemma anBC_app_comp (h : u.pt s = t) (k : v.pt t = p)
    (e : u ≫ v = w) (l : w.pt s = p) (Z : SFT U) :
    (anBC u h).app (Z.baseChange v) ≫ (anBC v k).app Z =
      (anFunctor s).map (Z.baseChangeCompIso u v w e).hom ≫ (anBC w l).app Z := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  change (Z.cart v).hom.pt (((Z.baseChange v).cart u).hom.pt x.val) =
    (Z.cart w).hom.pt ((Z.baseChangeCompIso u v w e).hom.hom.pt x.val)
  calc
    _ = (((Z.baseChange v).cart u).hom ≫ (Z.cart v).hom).pt x.val :=
      (Scheme.pt.pt_comp _ _ _).symm
    _ = ((Z.baseChangeCompIso u v w e).hom.hom ≫ (Z.cart w).hom).pt x.val :=
      congrArg (fun f => Scheme.Hom.pt f x.val) (Z.baseChangeCompIso_hom u v w e).symm
    _ = _ := Scheme.pt.pt_comp _ _ _

@[reassoc] lemma liftBC_anBC (h : u.pt s = t) (f : X.X ⟶ Y.X) (hf) :
    (anFunctor s).map (liftBC u f hf) ≫ (anBC u h).app Y =
      TopCat.ofHom (anAlong u h f hf) := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  change (Y.cart u).hom.pt ((liftBC u f hf).hom.pt x.val) = f.pt x.val
  erw [← Scheme.pt.pt_comp, liftBC_hom]

@[reassoc] lemma Cart.iso_anBC (c : Cart u X Y) (h : u.pt s = t) :
    (anFunctor s).map (c.iso (Y.cart u)).hom ≫ (anBC u h).app Y =
      TopCat.ofHom (c.an h) := by
  rw [← c.liftBC_eq]
  exact liftBC_anBC h c.hom c.over

@[reassoc] lemma postUnit_anBC [IsSFT u] (h : u.pt s = t) (X : SFT S) :
    (anFunctor s).map ((postUnit u).app X) ≫ (anBC u h).app (X.post u) =
      (anToPost u h).app X := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  change ((X.post u).cart u).hom.pt (((postUnit u).app X).hom.pt x.val) = x.val
  erw [← Scheme.pt.pt_comp, postUnit_hom, Scheme.pt.pt_id]

namespace CartNat

variable {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
variable (c : CartNat u F G) (h : u.pt s = t)

/-- Analytic comparison for a cartesian arrow of diagrams. -/
def an : F ⋙ anFunctor s ⟶ G ⋙ anFunctor t where
  app j := TopCat.ofHom ((c.app j).an h)
  naturality _ _ a := TopCat.hom_ext ((c.comm a).an h)

lemma an_app (j) : (c.an h).app j = TopCat.ofHom ((c.app j).an h) := rfl

lemma an_app_apply (j) (x) : (c.an h).app j x = (c.app j).ptHomeo h x := rfl

instance : IsIso (c.an h) :=
  have (j : J) : IsIso ((c.an h).app j) :=
    (TopCat.isIso_iff_isHomeomorph _).mpr ((c.app j).isHomeomorph_an h)
  NatIso.isIso_of_isIso_app _

end CartNat
end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell.Along

open Betti
open SFT (anFunctor anBC)

variable {S T U : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ} {p : U.pt ℂ}
  {u u' : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
variable {A A' : Cell (SFT S)} {B B' : Cell (SFT T)} {C : Cell (SFT U)}

/-- Betti pullback along a base map. -/
abbrev pullB (f : Along A B u) (R : Type) [Ring R] (i : ℤ) (h : u.pt s = t) :
    B.HB t R i →ₗ[R] A.HB s R i :=
  f.pullS R i (anBC u h)

variable (R : Type) [Ring R] (i : ℤ) (h : u.pt s = t)

lemma pullB_apply (f : Along A B u) (x) :
    f.pullB R i h x =
      (f.pull (P := via (anFunctor s) R) (viaPull R (anBC u h))).H i x := rfl

lemma IsCart.bijective_pullB {f : Along A B u} (hf : f.IsCart) :
    Function.Bijective (f.pullB R i h) :=
  hf.bijective_pullS R i _

lemma bijective_pullB_bc (B : Cell (SFT T)) :
    Function.Bijective ((B.bc u).pullB R i h) :=
  (B.isCart_bc u).bijective_pullB R i h

def IsCart.pullBEquiv {f : Along A B u} (hf : f.IsCart) :
    B.HB t R i ≃ₗ[R] A.HB s R i :=
  LinearEquiv.ofBijective _ (hf.bijective_pullB R i h)

lemma IsCart.pullBEquiv_apply {f : Along A B u} (hf : f.IsCart) (x) :
    hf.pullBEquiv R i h x = f.pullB R i h x := rfl

lemma pullB_lcomp (f : Along A B u) (a : A' ⟶ A) (x) :
    (f.lcomp a).pullB R i h x = Cell.pullB s R i a (f.pullB R i h x) :=
  f.pullS_lcomp R i _ a x

lemma pullB_rcomp (f : Along A B u) (b : B ⟶ B') (x) :
    (f.rcomp b).pullB R i h x = f.pullB R i h (Cell.pullB t R i b x) :=
  f.pullS_rcomp R i _ b x

lemma Comm.pullB {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (e : f.Comm g a b) (x) :
    Cell.pullB s R i a (g.pullB R i h x) = f.pullB R i h (Cell.pullB t R i b x) :=
  e.pullS R i _ x

lemma pullB_cast (f : Along A B u) (e : u = u') :
    (f.cast e).pullB R i (show u'.pt s = t by rw [← e]; exact h) = f.pullB R i h := by
  subst u'; rfl

lemma pullB_vert (s : S.pt ℂ) (a : A ⟶ A') :
    (vert a).pullB R i (Scheme.pt.pt_id s) = Cell.pullB s R i a :=
  pullS_vert R i a _ (SFT.anBC_app_id s)

lemma pullB_id (s : S.pt ℂ) (A : Cell (SFT S)) :
    (id A).pullB R i (Scheme.pt.pt_id s) = LinearMap.id :=
  pullS_id R i A _ (SFT.anBC_app_id s)

lemma pullB_unvert (s : S.pt ℂ) (f : Along A A' (𝟙 S)) :
    Cell.pullB s R i f.unvert = f.pullB R i (Scheme.pt.pt_id s) := by
  rw [← pullB_vert, vert_unvert]

lemma pullB_cast_id (s : S.pt ℂ) {u : S ⟶ S} (e : 𝟙 S = u) :
    ((id A).cast e).pullB R i (show u.pt s = s by rw [← e]; simp) = LinearMap.id := by
  subst u
  exact pullB_id R i s A

include h in
lemma pt_comp' (k : v.pt t = p) (e : u ≫ v = w) : w.pt s = p := by
  rw [← e, Scheme.pt.pt_comp, h, k]

lemma pullB_comp' (k : v.pt t = p)
    (w : S ⟶ U) (e : u ≫ v = w)
    (f : Along A B u) (g : Along B C v) (x) :
    (f.comp' g w e).pullB R i (pt_comp' h k e) x = f.pullB R i h (g.pullB R i k x) :=
  pullS_comp' R i _ f g w e _ _ (SFT.anBC_app_comp h k e (pt_comp' h k e)) x

lemma pullB_comp (k : v.pt t = p) (f : Along A B u) (g : Along B C v) (x) :
    (f.comp g).pullB R i (pt_comp' h k rfl) x = f.pullB R i h (g.pullB R i k x) :=
  pullB_comp' R i h k _ rfl f g x

lemma pullB_square {V : Scheme.{0}} {D : Cell (SFT V)} {q : V.pt ℂ}
    {a : S ⟶ V} {b : V ⟶ U}
    (k : v.pt t = p) (ha : a.pt s = q) (hb : b.pt q = p)
    {f : Along A B u} {g : Along B C v}
    {m : Along A D a} {n : Along D C b}
    (e : u ≫ v = a ≫ b) (comm : f.base ≫ g.base = m.base ≫ n.base)
    (x) :
    f.pullB R i h (g.pullB R i k x) = m.pullB R i ha (n.pullB R i hb x) := by
  have : f.comp' g _ e = m.comp n := by
    apply base_injective; rw [comp'_base, comp, comp'_base, comm]
  rw [← pullB_comp' R i h k _ e, this, pullB_comp R i ha hb]

lemma pullB_fac (f : Along A B u) (x) :
    f.pullB R i h x = Cell.pullB s R i f.hom ((B.bc u).pullB R i h x) := by
  rw [← pullB_lcomp, bc_fac]

lemma pullB_bc_comp' (k : v.pt t = p) (e : u ≫ v = w) (x) :
    ((C.bch v).bc u).pullB R i h ((C.bc v).pullB R i k x) =
      Cell.pullB s R i (C.bchCompIso u v w e).hom
        ((C.bc w).pullB R i (pt_comp' h k e) x) := by
  rw [← pullB_comp' R i h k w e, bc_comp', pullB_lcomp]

lemma pullB_bc (x) :
    (B.bc u).pullB R i h x =
      (B.mapS (SFT.baseChangeFunctor u) (anFunctor s) R i).symm
        (B.natS R i (anBC u h) x) :=
  pullS_bc R i _ B x

abbrev pullBAdd : Along A B u →+ (B.HB t R i →ₗ[R] A.HB s R i) :=
  pullSAdd R i (anBC u h)

lemma pullB_zero : (0 : Along A B u).pullB R i h = 0 :=
  pullS_zero R i _

lemma pullB_add (f g : Along A B u) :
    (f+g).pullB R i h = f.pullB R i h + g.pullB R i h :=
  pullS_add R i _ f g

variable {R} in
lemma postS_pullB (f : Along A B u) {D : Type} [Ring D] (a : R →+ D) (x) :
    A.postS _ i a (f.pullB R i h x) = f.pullB D i h (B.postS _ i a x) :=
  f.postS_pullS i _ a x

variable {i} in
lemma shiftB_pullB (f : Along A B u) {d j : ℤ} (e : d + j = i) (x) :
    A.shiftB s R e ((f.shift d).pullB R i h x) =
      f.pullB R j h (B.shiftB t R e x) :=
  f.shiftS_pullS R i _ e x

variable {i} in
lemma δB_pullB (f : Along A B u) (g : Along A' B' u)
    (a : A ⟶ A') (b : B ⟶ B') (hc : f.Comm g a b)
    {j : ℤ} (e : i + 1 = j) (x) :
    δB s R a e (f.pullB R i h x) =
      (cone a b f g hc).pullB R j h (δB t R b e x) :=
  f.δS_pullS R i _ g a b hc e x

section
variable {X X' : SFT S} {Y Y' : SFT T}

lemma singleB_pullB (f : X.X ⟶ Y.X) (hf) (x) :
    singleB s R i X ((single u f hf).pullB R i h x) =
      pullH R (SFT.anAlong u h f hf) i (singleB t R i Y x) :=
  singleS_pullS R i _ f hf _ (SFT.liftBC_anBC h f hf) x

lemma pairB_pullB (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X) (hf hg hc) (x) :
    pairB s R i a ((pair u a b f g hf hg hc).pullB R i h x) =
      relPullH R _ _ _ _ (SFT.anAlong_square u h hf hg hc) i (pairB t R i b x) :=
  pairS_pullS R i _ a b f g hf hg hc _ _
    (SFT.liftBC_anBC h f hf) (SFT.liftBC_anBC h g hg) _ x

lemma singleB_pullB_cart (c : SFT.Cart u X Y) (x) :
    singleB s R i X ((singleCart c).pullB R i h x) =
      pullH R (c.an h) i (singleB t R i Y x) :=
  singleB_pullB R i h c.hom c.over x

lemma pairB_pullB_cart (a : X ⟶ X') (b : Y ⟶ Y')
    (c : SFT.Cart u X Y) (c' : SFT.Cart u X' Y') (hc : c.Comm c' a b) (x) :
    pairB s R i a ((pairCart a b c c' hc).pullB R i h x) =
      relPullH R _ _ (c'.an h) (c.an h) (hc.an h) i (pairB t R i b x) :=
  pairB_pullB R i h a b c.hom c'.hom c.over c'.over hc.eq x

lemma pullB_unitB (x : R) :
    (singleCart (SFT.Cart.base u)).pullB R 0 h (unitB t R x) = unitB s R x := by
  apply (singleB s R 0 _).injective
  rw [singleB_pullB_cart, singleB_unitB, singleB_unitB]
  exact pullH_constClass ..

end

section
variable {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}

lemma mapS_pullB_cartAlong (M : Cell J) (c : SFT.CartNat u F G) (x) :
    M.mapS F _ R i ((M.cartAlong c).pullB R i h x) =
      M.natS R i (c.an h) (M.mapS G _ R i x) :=
  mapS_pullS_cartAlong R i _ M c _ (fun j => (c.app j).iso_anBC h) x

end

section
variable [IsSFT u]

lemma pullB_toPost (A : Cell (SFT S)) (x) :
    (A.toPost u).pullB R i h x =
      A.natS R i (SFT.anToPost u h) (A.mapS (SFT.postFunctor u) _ R i x) :=
  pullS_toPost A R i _ _ (SFT.postUnit_anBC h) x

variable {D : Type} [AddCommGroup D]
lemma pull_anBC_toPost (A : Cell (SFT S)) :
    (A.toPost u).pull (P := via (anFunctor s) D) (viaPull D (anBC u h)) =
      (A.cohNat (viaPull D (SFT.anToPost u h))).comp
        (A.cohMapIso (SFT.postFunctor u) (via (anFunctor t) D)).hom := by
  refine pull_toPost A _ _ fun X => ?_
  have := congrArg (fun f => Betti.pull D (TopCat.Hom.hom f)) (SFT.postUnit_anBC h X)
  simpa only [TopCat.hom_comp, Betti.pull_comp] using! this

end

end OAI.NumberTheory.Transcendence.Cell.Along
