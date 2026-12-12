module

public import OAI.NumberTheory.Transcendence.Deep.Et.AdicOps
public import OAI.NumberTheory.Transcendence.Geo.Along.Pull

/-! # Pullback of étale cohomology along base change

For `f : Cell.Along A B u`:
* `f.pullCet M`, `f.pullHet R i`: cochains and cohomology.
* `f.pullEtTower p i`, `f.pullETZ p i`, `f.pullET p i`.

`pullETZ` and `pullET` abbreviate `lim` and `rat` of `pullEtTower`;
`simp` unfolds these. For many operations it suffices to give
compatibility at the tower level; then use `congrArg ATower.Hom.rat` etc.
Performance tip: if manipulating defeq between etale cochains and cochain
functors or composites applied to schemes, this may help a lot:
`attribute [local irreducible] Et.pull Et.post CxSh.sectionCx CxSh.god`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite AlgebraicGeometry

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'
attribute [local irreducible] Cell.Along.pull Et.pull Et.post CxSh.sectionCx CxSh.god

variable {S T U : Scheme.{0}}
  {u u' : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
  {A A' : Cell (SFT S)} {B B' : Cell (SFT T)} {C : Cell (SFT U)}

namespace Et

def bc (u : S ⟶ T) (M : Type*) [AddCommGroup M] :
    Cx.NatX (via (SFT.forget T) M)
      ((SFT.baseChangeFunctor u).op ⋙ via (SFT.forget S) M) :=
  viaPull M (SFT.cartNat (𝟭 _) u).toNat

lemma bc_app (u : S ⟶ T) (M : Type*) [AddCommGroup M] (Y) :
    (bc u M).app Y = pull M (Y.unop.cart u).hom := rfl

lemma bc_linear (u : S ⟶ T) (M K : Type*) [AddCommGroup M] [Ring K] [Module K M] :
    (bc u M).Linear K :=
  fun Y => pull_linear M K (Y.unop.cart u).hom

end Et

namespace Cell.Along
open Et (via)

def pullCet (f : Along A B u) (M : Type*) [AddCommGroup M] :
    B.Cet M ⟶ₖ A.Cet M :=
  f.pull (Et.bc u M)

section

variable (M : Type*) [AddCommGroup M]

lemma pullCet_linear (f : Along A B u) (K : Type*) [Ring K] [Module K M] :
    (f.pullCet M).Linear K :=
  f.pull_linear (Et.bc_linear u M K)

@[simp] lemma pullCet_cast (f : Along A B u) (e : u = u') :
    (f.cast e).pullCet M = f.pullCet M := by cases e; rw [cast_rfl]

@[simp] lemma pullCet_vert (a : A ⟶ A') :
    (vert a).pullCet M = Cell.pull (via (SFT.forget S) M) a := by
  refine pull_vert a (Et.bc _ M) fun X => ?_
  exact congrArg (Et.pull M) (SFT.baseChangeIdIso_hom X).symm

@[simp] lemma pullCet_id :
    (id A).pullCet M = .id _ :=
  (pullCet_vert M _).trans (Cell.pull_id ..)

@[simp] lemma pullCet_comp' (f : Along A B u) (g : Along B C v) (e : u ≫ v = w) :
    (f.comp' g w e).pullCet M = (f.pullCet M).comp (g.pullCet M) := by
  refine pull_comp' f g _ e (Et.bc u M) (Et.bc v M) (Et.bc w M) fun X => ?_
  rw [Et.bc_app, Et.bc_app, Et.bc_app, Et.via_map, ← Et.pull_comp, ← Et.pull_comp]
  exact congrArg (Et.pull M) (SFT.baseChangeCompIso_hom u v w e).symm

@[simp] lemma pullCet_comp (f : Along A B u) (g : Along B C v) :
    (f.comp g).pullCet M = (f.pullCet M).comp (g.pullCet M) :=
  pullCet_comp' M f g rfl

@[simp] lemma pullCet_lcomp (f : Along A B u) (a : A' ⟶ A) :
    (f.lcomp a).pullCet M =
      (Cell.pull (via (SFT.forget S) M) a).comp (f.pullCet M) :=
  pull_lcomp (Et.bc u M) f a

@[simp] lemma pullCet_rcomp (f : Along A B u) (b : B ⟶ B') :
    (f.rcomp b).pullCet M =
      (f.pullCet M).comp (Cell.pull (via (SFT.forget T) M) b) :=
  pull_rcomp (Et.bc u M) f b

lemma Comm.pullCet {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) :
    (Cell.pull (via (SFT.forget S) M) a).comp (g.pullCet M) =
      (f.pullCet M).comp (Cell.pull (via (SFT.forget T) M) b) :=
  h.pull (Et.bc u M)

@[simp] lemma pullCet_zero : (0 : Along A B u).pullCet M = 0 :=
  pull_zero (Et.bc u M)

@[simp] lemma pullCet_add (f g : Along A B u) :
    (f+g).pullCet M = f.pullCet M + g.pullCet M :=
  pull_add (Et.bc u M) f g

lemma viaPost_pullCet {N : Type*} [AddCommGroup N] (a : M →+ N) (f : Along A B u) :
    (A.cohNat (Et.viaPost (SFT.forget S) a)).comp (f.pullCet M) =
      (f.pullCet N).comp (B.cohNat (Et.viaPost (SFT.forget T) a)) :=
  pull_square (Et.bc u M) f (Et.bc u N) _ _ fun X =>
    Et.post_pull a (X.cart u).hom

variable {X X' : SFT S} {Y Y' : SFT T}

lemma pullObj_bc_et (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    pullObj (Et.bc u M) f hf = Et.pull M f := by
  rw [pullObj, Et.bc_app, Et.via_map, ← Et.pull_comp]
  exact congrArg (Et.pull M) (SFT.liftBC_hom u f hf)

lemma pullCet_single (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    (cohSingleIso (via (SFT.forget S) M) X).hom.comp ((single u f hf).pullCet M) =
      (Et.pull M f).comp (cohSingleIso (via (SFT.forget T) M) Y).hom := by
  rw [← pullObj_bc_et M f hf]
  exact pull_single (Et.bc u M) f hf

lemma pullCet_pair (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (h : a.hom ≫ g = f ≫ b.hom) :
    (cohPairIso (via (SFT.forget S) M) a).hom.comp
        ((pair u a b f g hf hg h).pullCet M) =
      (Cx.fiber.map (Et.pull M g) (Et.pull M f)
        (by rw [Et.via_map, Et.via_map, ← Et.pull_comp, ← Et.pull_comp]
            exact congrArg (Et.pull M) h)).comp (cohPairIso (via (SFT.forget T) M) b).hom :=
  pull_pair_eq (Et.bc u M) a b f g hf hg h _ _
    (pullObj_bc_et M f hf) (pullObj_bc_et M g hg)

lemma pullCet_cartAlong {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
    (Z : Cell J) (c : SFT.CartNat u F G) :
    (Z.cohMapIso F (via (SFT.forget S) M)).hom.comp ((Z.cartAlong c).pullCet M) =
      (Z.cohNat (Et.viaPull M c.toNat)).comp (Z.cohMapIso G (via (SFT.forget T) M)).hom := by
  refine pull_cartAlong (Et.bc u M) Z c (Et.viaPull M c.toNat) fun j => ?_
  rw [Et.via_map, Et.bc_app, ← Et.pull_comp, Et.viaPull_app]
  exact congrArg (Et.pull M) (SFT.Cart.iso_hom _ _)

attribute [local implicit_reducible] SFT.postFunctor SFT.Hom.post in
lemma pullCet_toPost [IsSFT u] :
    (A.toPost u).pullCet M =
      (A.cohMapIso (SFT.postFunctor u) (via (SFT.forget T) M)).hom := by
  refine (pull_toPost A (Et.bc u M) (Cx.NatX.id _) fun X => ?_).trans ?_
  · rw [Et.via_map, Et.bc_app, ← Et.pull_comp]
    change Et.pull M (((SFT.postUnit u).app X).hom ≫ ((X.post u).cart u).hom) = _
    rw [SFT.postUnit_hom, Et.pull_id]
    rfl
  · rw [cohNat_id]; rfl

lemma pullCet_bc (u : S ⟶ T) (B : Cell (SFT T)) :
    (B.bc u).pullCet M = B.cohAlong _ (Et.bc u M) :=
  pull_bc (Et.bc u M) B

lemma pullCet_eq_bare (f : Along A B u) :
    (A.cohMapIso (SFT.forget S) (Et.cochains M)).inv.comp (f.pullCet M) =
      (Cell.pull (Et.cochains M) f.base).comp
        (B.cohMapIso (SFT.forget T) (Et.cochains M)).inv :=
  pull_eq_bare f (K := Et.cochains M) (Et.bc u M) (fun _ => rfl)

lemma IsCart.bijective_pullCet {f : Along A B u} (hf : f.IsCart) [IsIso u] (i) :
    Function.Bijective ((f.pullCet M).f i) := by
  refine hf.bijective_pull (Et.bc u M) (fun j k => ?_) i
  let e := (Et.cochains M).mapIso (asIso ((B.X j).cart u).hom).op
  exact Cx.iso_bijective e k

end

/-! ## Cohomology -/

def pullHet (f : Along A B u) (R : Type*) [Ring R] (i : ℤ) :
    B.Het R i →ₗ[R] A.Het R i :=
  (f.pullCet R).HLinear (f.pullCet_linear R R) i

section

variable (R : Type*) [Ring R] (i : ℤ)

lemma pullHet_apply (f : Along A B u) (x) :
    f.pullHet R i x = (f.pullCet R).H i x := rfl

@[simp] lemma pullHet_cast (f : Along A B u) (e : u = u') :
    (f.cast e).pullHet R i = f.pullHet R i := by cases e; rw [cast_rfl]

@[simp] lemma pullHet_vert (a : A ⟶ A') :
    (vert a).pullHet R i = pullEX (SFT.forget S) R i a :=
  LinearMap.ext fun _ => Cx.Hom.congr_H (pullCet_vert R a) _

@[simp] lemma pullHet_id : (id A).pullHet R i = LinearMap.id :=
  (pullHet_vert R i _).trans (pullEX_id ..)

@[simp] lemma pullHet_comp' (f : Along A B u) (g : Along B C v) (e : u ≫ v = w) :
    (f.comp' g w e).pullHet R i = f.pullHet R i ∘ₗ g.pullHet R i :=
  LinearMap.ext fun _ => by rw [pullHet_apply, pullCet_comp', Cx.Hom.comp_H]; rfl

@[simp] lemma pullHet_comp (f : Along A B u) (g : Along B C v) :
    (f.comp g).pullHet R i = f.pullHet R i ∘ₗ g.pullHet R i :=
  pullHet_comp' R i f g rfl

@[simp] lemma pullHet_lcomp (f : Along A B u) (a : A' ⟶ A) :
    (f.lcomp a).pullHet R i = pullEX (SFT.forget S) R i a ∘ₗ f.pullHet R i :=
  LinearMap.ext fun _ => by rw [pullHet_apply, pullCet_lcomp, Cx.Hom.comp_H]; rfl

@[simp] lemma pullHet_rcomp (f : Along A B u) (b : B ⟶ B') :
    (f.rcomp b).pullHet R i = f.pullHet R i ∘ₗ pullEX (SFT.forget T) R i b :=
  LinearMap.ext fun _ => by rw [pullHet_apply, pullCet_rcomp, Cx.Hom.comp_H]; rfl

lemma Comm.pullHet {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) (x) :
    pullEX (SFT.forget S) R i a (g.pullHet R i x) =
      f.pullHet R i (pullEX (SFT.forget T) R i b x) :=
  Cx.square_H_apply (h.pullCet R) x

@[simp] lemma pullHet_zero : (0 : Along A B u).pullHet R i = 0 :=
  LinearMap.ext fun _ => by rw [pullHet_apply, pullCet_zero, Cx.Hom.zero_H]; rfl

@[simp] lemma pullHet_add (f g : Along A B u) :
    (f+g).pullHet R i = f.pullHet R i + g.pullHet R i :=
  LinearMap.ext fun _ => by rw [pullHet_apply, pullCet_add, Cx.Hom.add_H]; rfl

lemma IsCart.bijective_pullHet {f : Along A B u} (hf : f.IsCart) [IsIso u] :
    Function.Bijective (f.pullHet R i) :=
  Cx.Hom.qiso_of_bijective _ (hf.bijective_pullCet R) i

lemma postEX_pullHet {R' : Type*} [Ring R'] (a : R →+ R') (f : Along A B u) (x) :
    A.postEX (SFT.forget S) i a (f.pullHet R i x) =
      f.pullHet R' i (B.postEX (SFT.forget T) i a x) :=
  Cx.square_H_apply (viaPost_pullCet R a f) x

lemma singleEX_pullHet {X : SFT S} {Y : SFT T}
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) (x) :
    singleEX (SFT.forget S) R i X ((single u f hf).pullHet R i x) =
      Et.pullH R f i (singleEX (SFT.forget T) R i Y x) :=
  Cx.square_H_apply (pullCet_single R f hf) x

lemma mapEX_pullHet_cartAlong {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
    (Z : Cell J) (c : SFT.CartNat u F G) (x) :
    Z.mapEX F (SFT.forget S) R i ((Z.cartAlong c).pullHet R i x) =
      Z.natEX R i c.toNat (Z.mapEX G (SFT.forget T) R i x) :=
  Cx.square_H_apply (pullCet_cartAlong R Z c) x

attribute [local implicit_reducible] SFT.postFunctor SFT.Hom.post in
lemma pullHet_toPost [IsSFT u] (x) :
    (A.toPost u).pullHet R i x = A.mapEX (SFT.postFunctor u) (SFT.forget T) R i x :=
  Cx.Hom.congr_H (i := i) (pullCet_toPost (A := A) (u := u) R) x

variable {i} {j s : ℤ}

lemma shiftEX_pullHet (f : Along A B u) (h : s+j=i) (x) :
    A.shiftEX (SFT.forget S) R h ((f.shift s).pullHet R i x) =
      f.pullHet R j (B.shiftEX (SFT.forget T) R h x) := by
  rw [pullHet_apply, pullCet, pullHet_apply, pullCet]
  exact f.HShift_pull (Et.bc u R) h x

lemma δEX_pullHet {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) (d : i+1=j) (x) :
    δEX (SFT.forget S) R a d (f.pullHet R i x) =
      (cone a b f g h).pullHet R j (δEX (SFT.forget T) R b d x) := by
  rw [pullHet_apply, pullCet, pullHet_apply, pullCet]
  exact DFunLike.congr_fun ((coneLES_pull (Et.bc u R) h).comm_δ d) x

end

/-! ## Adic -/

open Deep

def pullEtTower (f : Along A B u) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    (B.etTower p i).Hom (A.etTower p i) where
  f n := (f.pullHet (ZMod (p^n)) i).toAddMonoidHom
  comm h x := postEX_pullHet _ i ((ATower.base p).map h) f x

@[simp] abbrev pullETZ (f : Along A B u) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    B.ETZ p i →ₗ[ℤ_[p]] A.ETZ p i :=
  (f.pullEtTower p i).lim

@[simp] abbrev pullET (f : Along A B u) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    B.ET p i →ₗ[ℚ_[p]] A.ET p i :=
  (f.pullEtTower p i).rat

variable (p : ℕ) [Fact p.Prime] (i : ℤ)

@[simp] lemma pullEtTower_f (f : Along A B u) (n) :
    (f.pullEtTower p i).f n = (f.pullHet (ZMod (p^n)) i).toAddMonoidHom := rfl

@[simp] lemma pullEtTower_cast (f : Along A B u) (e : u = u') :
    (f.cast e).pullEtTower p i = f.pullEtTower p i := by cases e; rw [cast_rfl]

@[simp] lemma pullEtTower_vert (a : A ⟶ A') :
    (vert a).pullEtTower p i = pullEtTowerX (SFT.forget S) p i a := by ext; simp

@[simp] lemma pullEtTower_id : (id A).pullEtTower p i = .id _ := by ext; simp

@[simp] lemma pullEtTower_comp' (f : Along A B u) (g : Along B C v) (e : u ≫ v = w) :
    (f.comp' g w e).pullEtTower p i = (f.pullEtTower p i).comp (g.pullEtTower p i) := by
  ext; simp

@[simp] lemma pullEtTower_comp (f : Along A B u) (g : Along B C v) :
    (f.comp g).pullEtTower p i = (f.pullEtTower p i).comp (g.pullEtTower p i) := by
  ext; simp

@[simp] lemma pullEtTower_lcomp (f : Along A B u) (a : A' ⟶ A) :
    (f.lcomp a).pullEtTower p i =
      (pullEtTowerX (SFT.forget S) p i a).comp (f.pullEtTower p i) := by ext; simp

@[simp] lemma pullEtTower_rcomp (f : Along A B u) (b : B ⟶ B') :
    (f.rcomp b).pullEtTower p i =
      (f.pullEtTower p i).comp (pullEtTowerX (SFT.forget T) p i b) := by ext; simp

lemma Comm.pullEtTower {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) :
    (pullEtTowerX (SFT.forget S) p i a).comp (g.pullEtTower p i) =
      (f.pullEtTower p i).comp (pullEtTowerX (SFT.forget T) p i b) := by
  rw [← pullEtTower_lcomp, ← pullEtTower_rcomp, h.eq]

@[simp] lemma pullEtTower_zero : (0 : Along A B u).pullEtTower p i = 0 := by ext; simp

@[simp] lemma pullEtTower_add (f g : Along A B u) :
    (f+g).pullEtTower p i = f.pullEtTower p i + g.pullEtTower p i := by ext; simp

def pullEtTowerAdd : Along A B u →+ (B.etTower p i).Hom (A.etTower p i) where
  toFun f := f.pullEtTower p i
  map_zero' := pullEtTower_zero p i
  map_add' := pullEtTower_add p i

lemma IsCart.bijective_pullEtTower {f : Along A B u} (hf : f.IsCart) [IsIso u] (n) :
    Function.Bijective ((f.pullEtTower p i).f n) :=
  hf.bijective_pullHet (ZMod _) i

lemma IsCart.bijective_pullETZ {f : Along A B u} (hf : f.IsCart) [IsIso u] :
    Function.Bijective (f.pullETZ p i) :=
  (f.pullEtTower p i).lim_bijective (hf.bijective_pullEtTower p i)

lemma IsCart.bijective_pullET {f : Along A B u} (hf : f.IsCart) [IsIso u] :
    Function.Bijective (f.pullET p i) :=
  (f.pullEtTower p i).rat_bijective (hf.bijective_pullEtTower p i)

lemma singleEtTowerX_pullEtTower {X : SFT S} {Y : SFT T}
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    (singleEtTowerX (SFT.forget S) p i X).comp ((single u f hf).pullEtTower p i) =
      (Et.pullTower p i f).comp (singleEtTowerX (SFT.forget T) p i Y) :=
  ATower.Hom.ext fun n x => singleEX_pullHet (ZMod (p^n)) i f hf x

lemma mapEtTowerX_pullEtTower_cartAlong {J : Type*} [Category* J]
    {F : J ⥤ SFT S} {G : J ⥤ SFT T}
    (Z : Cell J) (c : SFT.CartNat u F G) :
    (Z.mapEtTowerX F (SFT.forget S) p i).comp ((Z.cartAlong c).pullEtTower p i) =
      (Z.natEtTowerX p i c.toNat).comp (Z.mapEtTowerX G (SFT.forget T) p i) :=
  ATower.Hom.ext fun n x => mapEX_pullHet_cartAlong (ZMod (p^n)) i Z c x

attribute [local implicit_reducible] SFT.postFunctor SFT.Hom.post in
lemma pullEtTower_toPost [IsSFT u] :
    (A.toPost u).pullEtTower p i = A.mapEtTowerX (SFT.postFunctor u) (SFT.forget T) p i :=
  ATower.Hom.ext fun n x => pullHet_toPost (ZMod (p^n)) i x

variable {i} {j s : ℤ}

lemma shiftEtTowerX_pullEtTower (f : Along A B u) (h : s+j=i) :
    (A.shiftEtTowerX (SFT.forget S) p h).comp ((f.shift s).pullEtTower p i) =
      (f.pullEtTower p j).comp (B.shiftEtTowerX (SFT.forget T) p h) :=
  ATower.Hom.ext fun n x => shiftEX_pullHet (ZMod (p^n)) f h x

lemma δEtTowerX_pullEtTower {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) (d : i+1=j) :
    (δEtTowerX (SFT.forget S) p a d).comp (f.pullEtTower p i) =
      ((cone a b f g h).pullEtTower p j).comp (δEtTowerX (SFT.forget T) p b d) :=
  ATower.Hom.ext fun n x => δEX_pullHet (ZMod (p^n)) h d x

end Cell.Along
end OAI.NumberTheory.Transcendence
