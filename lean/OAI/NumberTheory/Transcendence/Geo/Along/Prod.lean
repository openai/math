module

public import OAI.NumberTheory.Transcendence.Geo.Along.Pull
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Cross

/-!
# External product over base maps

* `Along.prod`, `prod_comp'`, `prod_bc`, `IsCart.act_prod`, `Comm.prod`.
* `comm_prod_single`, `comm_cartAlong_tensorComparison`.
* `Cell.postProd` and `Along.comm_postProd`.
* `Along.pull_prod`: compatibility with a pair of external products
  (`Cx.Cross`) provided the natural transformations respect the
  products at each pair of schemes.
* `prod_base_spot`: spots of the base map of a product determined
  by the projections.
* `SFT.bcProd`, `Cell.bchProdIso`: product preservation by base change.

In addition to the local attributes suggested in `Along.Basic`, for
working with entries try:
```
attribute [local implicit_reducible] SFT.prodFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_prod_obj SFT.prodFunctor_obj'
```
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_comp_obj OAI.NumberTheory.Transcendence.Cell.functor_id_obj
attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'

universe u

attribute [local implicit_reducible] SFT.prodFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_prod_obj

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{u}}

/-- Base change of external products. -/
def bcProd (u : S ⟶ T) :
    prodFunctor T ⋙ baseChangeFunctor u ≅
      (baseChangeFunctor u).prod (baseChangeFunctor u) ⋙ prodFunctor S :=
  NatIso.ofComponents (fun p => baseChangeProdIso p.1 p.2 u)
    (fun f => baseChangeProdIso_naturality f.1 f.2 u)

@[simp] lemma bcProd_app (u : S ⟶ T) (p : SFT T × SFT T) :
    (bcProd u).app p = baseChangeProdIso p.1 p.2 u := rfl
@[simp] lemma bcProd_hom_app (u : S ⟶ T) (p : SFT T × SFT T) :
    (bcProd u).hom.app p = (baseChangeProdIso p.1 p.2 u).hom := rfl
@[simp] lemma bcProd_inv_app (u : S ⟶ T) (p : SFT T × SFT T) :
    (bcProd u).inv.app p = (baseChangeProdIso p.1 p.2 u).inv := rfl

lemma prodFunctor_obj' (p : SFT S × SFT S) : (prodFunctor S).obj p = p.1.prod p.2 := rfl

end AlgebraicGeometry.SFT

attribute [local simp] SFT.prodFunctor_obj'

namespace OAI.NumberTheory.Transcendence.Cell

variable {S T U V : Scheme.{u}}
  {A A' A'' : Cell (SFT S)} {B B' B'' : Cell (SFT T)} {C C' : Cell (SFT U)}
  {D : Cell (SFT V)}
  {u u' : S ⟶ T} {v v' : T ⟶ U} {w : S ⟶ U}

variable {A₁ A₁' : Cell (SFT S)} {B₁ B₁' : Cell (SFT T)}

def bchProdIso (B B' : Cell (SFT T)) (u : S ⟶ T) :
    (B.prodCell B').bch u ≅ (B.bch u).prodCell (B'.bch u) :=
  (tensorComparisonIso B B' (SFT.bcProd u).symm).symm

lemma bchProdIso_inv (B B' : Cell (SFT T)) (u : S ⟶ T) :
    (B.bchProdIso B' u).inv = tensorComparison B B' (SFT.bcProd u).inv := rfl

lemma bchProdIso_hom_spot (B B' : Cell (SFT T)) (u : S ⟶ T) (i) :
    (B.bchProdIso B' u).hom.Spot i i
      (of (SFT.baseChangeProdIso (B.X i.1) (B'.X i.2) u).hom) :=
  tensorComparisonIso_inv_spot B B' (SFT.bcProd u).symm i

lemma bchProdIso_inv_spot (B B' : Cell (SFT T)) (u : S ⟶ T) (i) :
    (B.bchProdIso B' u).inv.Spot i i
      (of (SFT.baseChangeProdIso (B.X i.1) (B'.X i.2) u).inv) :=
  tensorComparison_spot B B' (SFT.bcProd u).inv i

@[reassoc] lemma bchProdIso_inv_naturality (u : S ⟶ T) (a : B ⟶ B₁) (b : B' ⟶ B₁') :
    prodMap (bchMap u a) (bchMap u b) ≫ (B₁.bchProdIso B₁' u).inv =
      (B.bchProdIso B' u).inv ≫ bchMap u (prodMap a b) :=
  tensorComparison_naturality (SFT.bcProd u).inv a b

namespace Along

def prod (f : Along A B u) (f' : Along A' B' u) :
    Along (A.prodCell A') (B.prodCell B') u :=
  ⟨prodMap f.hom f'.hom ≫ (B.bchProdIso B' u).inv⟩

lemma prod_hom (f : Along A B u) (f' : Along A' B' u) :
    (f.prod f').hom = prodMap f.hom f'.hom ≫ (B.bchProdIso B' u).inv := rfl

lemma IsCart.prod {f : Along A B u} {f' : Along A' B' u} (hf : f.IsCart) (hf' : f'.IsCart) :
    (f.prod f').IsCart := by
  rw [IsCart, prod_hom]
  have := hf.isIso
  have := hf'.isIso
  infer_instance

lemma prod_cast (f : Along A B u) (f' : Along A' B' u) (e : u = u') :
    (f.cast e).prod (f'.cast e) = (f.prod f').cast e := by subst u'; rfl

lemma prod_bc (B B' : Cell (SFT T)) (u : S ⟶ T) :
    (B.bc u).prod (B'.bc u) =
      ((B.prodCell B').bc u).lcomp (B.bchProdIso B' u).inv := by
  apply ext; simp [prod_hom]

lemma prod_lcomp (f : Along A B u) (f' : Along A' B' u)
    (a : A₁ ⟶ A) (a' : A₁' ⟶ A') :
    (f.lcomp a).prod (f'.lcomp a') = (f.prod f').lcomp (prodMap a a') := by
  apply ext; simp [prod_hom, tensorMap_comp]

lemma prod_rcomp (f : Along A B u) (f' : Along A' B' u)
    (b : B ⟶ B₁) (b' : B' ⟶ B₁') :
    (f.rcomp b).prod (f'.rcomp b') = (f.prod f').rcomp (prodMap b b') := by
  apply ext; simp [prod_hom, tensorMap_comp, bchProdIso_inv_naturality]

lemma Comm.prod {f : Along A B u} {f' : Along A' B' u}
    {g : Along A₁ B₁ u} {g' : Along A₁' B₁' u}
    {a : A ⟶ A₁} {b : B ⟶ B₁} {a' : A' ⟶ A₁'} {b' : B' ⟶ B₁'}
    (h : f.Comm g a b) (h' : f'.Comm g' a' b') :
    (f.prod f').Comm (g.prod g') (prodMap a a') (prodMap b b') := by
  rw [Comm, ← prod_lcomp, ← prod_rcomp, h.eq, h'.eq]

/-! ## Entries -/

section
variable {f : Along A B u} {f' : Along A' B' u}
  {i : A.ι} {i' : A'.ι} {j : B.ι} {j' : B'.ι}

lemma prod_hom_f (f : Along A B u) (f' : Along A' B' u) (i j) :
    (f.prod f').hom.f i j =
      ZArrow.comp (ZArrow.tensorZ (SFT.prodFunctor S) (f.hom.f i.1 j.1) (f'.hom.f i.2 j.2))
        (of (SFT.baseChangeProdIso (B.X j.1) (B'.X j.2) u).inv) := by
  rw [prod_hom, (B.bchProdIso_inv_spot B' u j).pre]; rfl

lemma prod_hom_spot {a a'} (h : f.hom.Spot i j a) (h' : f'.hom.Spot i' j' a') :
    (f.prod f').hom.Spot (i,i') (j,j')
      (ZArrow.comp (ZArrow.tensorZ (SFT.prodFunctor S) a a')
        (of (SFT.baseChangeProdIso (B.X j) (B'.X j') u).inv)) :=
  (h.tensorMap (SFT.prodFunctor S) h').comp (B.bchProdIso_inv_spot B' u (j,j'))

lemma hom_spot_of_base {a}
    (h : f.base.Spot i j (downZ ((B.X j).cart u) a)) :
    f.hom.Spot i j a := by
  refine ⟨⟨?_, fun k e => ?_⟩, fun k e => ?_⟩
  · apply downZ_injective ((B.X j).cart u)
    rw [← base_f, h.eq]
  · apply downZ_injective ((B.X k).cart u)
    rw [← base_f, h.off k e, map_zero]
  · apply downZ_injective ((B.X j).cart u)
    rw [← base_f, h.off' k e, map_zero]

lemma spot_over {x} (h : f.base.Spot i j (of x)) :
    x ≫ (B.X j).π = (A.X i).π ≫ u :=
  f.supported i j x (by rw [h.eq]; simp)

lemma hom_spot_lift {x} (h : f.base.Spot i j (of x)) :
    f.hom.Spot i j (of (SFT.liftBC u x (spot_over h))) := by
  apply hom_spot_of_base
  simpa using h

open SFT (fst snd)

lemma prod_base_spot {x x'} (h : f.base.Spot i j (of x)) (h' : f'.base.Spot i' j' (of x'))
    {p : ((A.X i).prod (A'.X i')).X ⟶ ((B.X j).prod (B'.X j')).X}
    (hfst : p ≫ (fst _ _).hom = (fst _ _).hom ≫ x)
    (hsnd : p ≫ (snd _ _).hom = (snd _ _).hom ≫ x') :
    (f.prod f').base.Spot (i,i') (j,j') (of p) := by
  refine (base_spot (prod_hom_spot (hom_spot_lift h) (hom_spot_lift h'))).congr ?_
  simp [SFT.baseChangeProdIso]
  apply congrArg of
  apply (SFT.prod_pb _ _).hom_ext
  · rw [hfst]
    simp
  · rw [hsnd]
    simp

lemma prod_base_spot_cart {x : SFT.Cart u (A.X i) (B.X j)}
    {x' : SFT.Cart u (A'.X i') (B'.X j')}
    (h : f.base.Spot i j (of x.hom)) (h' : f'.base.Spot i' j' (of x'.hom)) :
    (f.prod f').base.Spot (i,i') (j,j') (of (x.prod x').hom) :=
  prod_base_spot h h' (x.prod_fst x') (x.prod_snd x')

lemma prod_bc_base_spot (B B' : Cell (SFT T)) (u : S ⟶ T) (j) :
    ((B.bc u).prod (B'.bc u)).base.Spot j j
      (of (((B.X j.1).cart u).prod ((B'.X j.2).cart u)).hom) :=
  prod_base_spot_cart (bc_base_spot B u _) (bc_base_spot B' u _)

end

/-! ## Composition -/

lemma comp'_base_spot {f : Along A B u} {g : Along B C v} {i j k} {x y}
    (e : u ≫ v = w) (h : f.base.Spot i j (of x)) (k' : g.base.Spot j k (of y)) :
    (f.comp' g w e).base.Spot i k (of (x ≫ y)) := by
  rw [comp'_base]
  exact (h.comp k').congr (by simp)

private lemma prod_comp'_bc_aux (C C' : Cell (SFT U)) (e : u ≫ v = w) :
    (((C.bch v).bc u).comp' (C.bc v) w e).prod
        (((C'.bch v).bc u).comp' (C'.bc v) w e) =
      (((C.bch v).bc u).prod ((C'.bch v).bc u)).comp'
        ((C.bc v).prod (C'.bc v)) w e := by
  symm
  apply base_injective
  ext i
  refine (comp'_base_spot e
      (prod_bc_base_spot (C.bch v) (C'.bch v) u i) (prod_bc_base_spot C C' v i)).compare
    (prod_base_spot
      (comp'_base_spot e (bc_base_spot (C.bch v) u i.1) (bc_base_spot C v i.1))
      (comp'_base_spot e (bc_base_spot (C'.bch v) u i.2) (bc_base_spot C' v i.2)) ?_ ?_) rfl _
  all_goals simp

private lemma prod_comp'_bc (f : Along A (C.bch v) u) (f' : Along A' (C'.bch v) u)
    (e : u ≫ v = w) :
    (f.comp' (C.bc v) w e).prod (f'.comp' (C'.bc v) w e) =
      (f.prod f').comp' ((C.bc v).prod (C'.bc v)) w e := by
  rw [← bc_fac f, ← bc_fac f']
  simp only [prod_lcomp, lcomp_comp', prod_comp'_bc_aux]

lemma prod_comp' (f : Along A B u) (f' : Along A' B' u)
    (g : Along B C v) (g' : Along B' C' v)
    (w : S ⟶ U) (e : u ≫ v = w) :
    (f.comp' g w e).prod (f'.comp' g' w e) = (f.prod f').comp' (g.prod g') w e := by
  rw [← bc_fac g, ← bc_fac g']
  simp only [prod_lcomp, ← rcomp_comp', prod_comp'_bc, prod_rcomp]

lemma prod_comp (f : Along A B u) (f' : Along A' B' u)
    (g : Along B C v) (g' : Along B' C' v) :
    (f.comp g).prod (f'.comp g') = (f.prod f').comp (g.prod g') :=
  prod_comp' ..

lemma prod_id (A A' : Cell (SFT S)) : (id A).prod (id A') = id _ := by
  apply (isCart_id A).prod (isCart_id A') |>.comp_injective _ (Category.id_comp _)
  dsimp only
  rw [← prod_comp', vert_comp', vert_comp', vert_comp']
  simp

lemma prod_vert (a : A ⟶ A₁) (a' : A' ⟶ A₁') :
    (vert a).prod (vert a') = vert (prodMap a a') := by
  have h {M N : Cell (SFT S)} (b : M ⟶ N) : vert b = (id N).lcomp b := by
    apply base_injective; simp [id]
  rw [h a, h a', h (prodMap a a'), prod_lcomp, prod_id]

lemma IsCart.lift_prod {g : Along B C v} {g' : Along B' C' v}
    (hg : g.IsCart) (hg' : g'.IsCart) (k : Along A C w) (k' : Along A' C' w)
    (u : S ⟶ T) (e : u ≫ v = w) :
    (hg.prod hg').lift (k.prod k') u e = (hg.lift k u e).prod (hg'.lift k' u e) := by
  apply (hg.prod hg').comp_injective _ e
  simp [← prod_comp']

lemma IsCart.act_prod {f : Along A B u} {f' : Along A' B' u}
    (hf : f.IsCart) (hf' : f'.IsCart) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (hf.prod hf').act σ e = (hf.act σ e).prod (hf'.act σ e) :=
  hf.lift_prod hf' f f' σ e

/-! ## Biadditivity -/

@[simp] lemma prod_zero_left (f' : Along A' B' u) :
    (0 : Along A B u).prod f' = 0 := by
  apply ext; simp [prod_hom]

@[simp] lemma prod_zero_right (f : Along A B u) :
    f.prod (0 : Along A' B' u) = 0 := by
  apply ext; simp [prod_hom]

@[simp] lemma prod_add_left (f g : Along A B u) (f' : Along A' B' u) :
    (f + g).prod f' = f.prod f' + g.prod f' := by
  apply ext; simp [prod_hom]

@[simp] lemma prod_add_right (f : Along A B u) (f' g' : Along A' B' u) :
    f.prod (f' + g') = f.prod f' + f.prod g' := by
  apply ext; simp [prod_hom]

def prodAdd :
    Along A B u →+ Along A' B' u →+ Along (A.prodCell A') (B.prodCell B') u :=
  .mk' (fun f => .mk' f.prod (prod_add_right f))
    (fun _ _ => AddMonoidHom.ext fun _ => prod_add_left ..)

@[simp] lemma prodAdd_apply (f : Along A B u) (f' : Along A' B' u) :
    prodAdd f f' = f.prod f' := rfl

@[simp] lemma prod_neg_left (x : Along A B u) (g : Along A' B' u) :
    (-x).prod g = -x.prod g :=
  map_neg (prodAdd.flip g) x

@[simp] lemma prod_sub_left (x y : Along A B u) (g : Along A' B' u) :
    (x - y).prod g = x.prod g - y.prod g :=
  map_sub (prodAdd.flip g) x y

@[simp] lemma prod_nsmul_left (n : ℕ) (x : Along A B u) (g : Along A' B' u) :
    (n • x).prod g = n • x.prod g :=
  map_nsmul (prodAdd.flip g) n x

@[simp] lemma prod_zsmul_left (n : ℤ) (x : Along A B u) (g : Along A' B' u) :
    (n • x).prod g = n • x.prod g :=
  map_zsmul (prodAdd.flip g) n x

lemma prod_sum_left {ι : Type*} (s : Finset ι) (x : ι → Along A B u) (g : Along A' B' u) :
    (∑ i ∈ s, x i).prod g = ∑ i ∈ s, (x i).prod g :=
  map_sum (prodAdd.flip g) x s

@[simp] lemma prod_neg_right (x : Along A' B' u) (g : Along A B u) :
    g.prod (-x) = -g.prod x :=
  map_neg (prodAdd g) x

@[simp] lemma prod_sub_right (x y : Along A' B' u) (g : Along A B u) :
    g.prod (x - y) = g.prod x - g.prod y :=
  map_sub (prodAdd g) x y

@[simp] lemma prod_nsmul_right (n : ℕ) (x : Along A' B' u) (g : Along A B u) :
    g.prod (n • x) = n • g.prod x :=
  map_nsmul (prodAdd g) n x

@[simp] lemma prod_zsmul_right (n : ℤ) (x : Along A' B' u) (g : Along A B u) :
    g.prod (n • x) = n • g.prod x :=
  map_zsmul (prodAdd g) n x

lemma prod_sum_right {ι : Type*} (s : Finset ι) (x : ι → Along A' B' u) (g : Along A B u) :
    g.prod (∑ i ∈ s, x i) = ∑ i ∈ s, g.prod (x i) :=
  map_sum (prodAdd g) x s

/-! ## Basic compatibility -/

section
open SFT (fst snd prodFunctor)
variable {X X' : SFT S} {Y Y' : SFT T}

lemma comm_prod_single (u : S ⟶ T)
    (f : X.X ⟶ Y.X) (f' : X'.X ⟶ Y'.X)
    (p : (X.prod X').X ⟶ (Y.prod Y').X)
    (hf hf' hp)
    (hfst : p ≫ (fst _ _).hom = (fst _ _).hom ≫ f)
    (hsnd : p ≫ (snd _ _).hom = (snd _ _).hom ≫ f') :
    ((single u f hf).prod (single u f' hf')).Comm (single u p hp)
      (tensorSingleIso (prodFunctor S) X X').hom
      (tensorSingleIso (prodFunctor T) Y Y').hom := by
  rw [comm_iff_base]
  ext ⟨⟨⟩,⟨⟩⟩
  exact (((tensorSingleIso_hom_spot (prodFunctor S) X X' ((),()) ()).map _).comp
    (single_base_spot u p hp)).compare
    ((prod_base_spot (single_base_spot u f hf) (single_base_spot u f' hf') hfst hsnd).comp
      ((tensorSingleIso_hom_spot (prodFunctor T) Y Y' ((),()) ()).map _))
    (by simp) _

lemma comm_prod_singleCart (x : SFT.Cart u X Y) (x' : SFT.Cart u X' Y') :
    ((singleCart x).prod (singleCart x')).Comm (singleCart (x.prod x'))
      (tensorSingleIso (prodFunctor S) X X').hom
      (tensorSingleIso (prodFunctor T) Y Y').hom :=
  comm_prod_single u _ _ _ _ _ _ (x.prod_fst x') (x.prod_snd x')
end

lemma comm_cartAlong_tensorComparison
    {J J' K : Type*} [Category* J] [Category* J'] [Category* K]
    {F : J ⥤ SFT S} {F' : J' ⥤ SFT S} {W : K ⥤ SFT S}
    {G : J ⥤ SFT T} {G' : J' ⥤ SFT T} {V : K ⥤ SFT T}
    {P : J × J' ⥤ K}
    (c : SFT.CartNat u F G) (c' : SFT.CartNat u F' G') (d : SFT.CartNat u W V)
    (τ : F.prod F' ⋙ SFT.prodFunctor S ⟶ P ⋙ W)
    (σ : G.prod G' ⋙ SFT.prodFunctor T ⟶ P ⋙ V)
    (h : ∀ x y, ((c.app x).prod (c'.app y)).Comm (d.app (P.obj (x,y)))
      (τ.app (x,y)) (σ.app (x,y)))
    (M : Cell J) (N : Cell J') :
    ((M.cartAlong c).prod (N.cartAlong c')).Comm
      ((tensor P M N).cartAlong d)
      (tensorComparison M N τ) (tensorComparison M N σ) := by
  rw [comm_iff_base]
  ext i
  exact (((tensorComparison_spot M N τ i).map _).comp
    ((tensor P M N).cartAlong_base_spot d i)).compare
    ((prod_base_spot_cart (M.cartAlong_base_spot c i.1)
      (N.cartAlong_base_spot c' i.2)).comp ((tensorComparison_spot M N σ i).map _))
    (by simp [(h _ _).eq]) _

end Along

/-! ## Posting a product -/

section
variable (u) [IsSFT u]

def postProd (A A' : Cell (SFT S)) :
    (A.prodCell A').post u ⟶ (A.post u).prodCell (A'.post u) :=
  ((A.toPost u).prod (A'.toPost u)).vertDesc

lemma toPost_postProd (A A' : Cell (SFT S)) :
    ((A.prodCell A').toPost u).rcomp (postProd u A A') = (A.toPost u).prod (A'.toPost u) :=
  Along.vertDesc_fac ..

@[reassoc (attr := simp)] lemma toPost_postProd_base (A A' : Cell (SFT S)) :
    ((A.prodCell A').toPost u).base ≫ bareMap (postProd u A A') =
      ((A.toPost u).prod (A'.toPost u)).base :=
  Along.vertDesc_base ..

@[reassoc] lemma postProd_naturality (f : A ⟶ A₁) (f' : A' ⟶ A₁') :
    postMap u (prodMap f f') ≫ postProd u A₁ A₁' =
      postProd u A A' ≫ prodMap (postMap u f) (postMap u f') := by
  apply bareMap_injective
  apply (cancel_epi ((A.prodCell A').toPost u).base).mp
  simp [← (comm_toPost u (prodMap f f')).base_assoc,
    ((comm_toPost u f).prod (comm_toPost u f')).base]

end

namespace Along

lemma comm_postProd (i : S ⟶ T) (k : U ⟶ V) (z : T ⟶ V) [IsSFT i] [IsSFT k]
    (e : w ≫ k = i ≫ z) (f : Along A C w) (f' : Along A' C' w) :
    ((f.prod f').post i k z e).Comm
      ((f.post i k z e).prod (f'.post i k z e))
      (postProd i A A') (postProd k C C') := by
  rw [comm_iff_base]
  apply (cancel_epi ((A.prodCell A').toPost i).base).mp
  simp
  rw [← comp'_base _ _ _ rfl, ← comp'_base _ _ _ e,
    ← prod_comp', ← prod_comp', ← post_fac, ← post_fac]

/-! ## Pullback -/

open Opposite
open SFT (prodFunctor baseChangeFunctor)
open Cx (NatX Cross)


lemma pull_prod {P : (SFT S)ᵒᵖ ⥤ Cx} {P' : (SFT S)ᵒᵖ ⥤ Cx} {R : (SFT S)ᵒᵖ ⥤ Cx}
    {Q : (SFT T)ᵒᵖ ⥤ Cx} {Q' : (SFT T)ᵒᵖ ⥤ Cx} {W : (SFT T)ᵒᵖ ⥤ Cx}
    (p : Cross (prodFunctor S) P P' R) (q : Cross (prodFunctor T) Q Q' W)
    (f : Along A B u) (f' : Along A' B' u)
    (α : NatX Q ((baseChangeFunctor u).op ⋙ P))
    (β : NatX Q' ((baseChangeFunctor u).op ⋙ P'))
    (γ : NatX W ((baseChangeFunctor u).op ⋙ R))
    (h : ∀ X Y : SFT T, (q.app X Y).Maps (p.app (X.baseChange u) (Y.baseChange u))
      (α.app (op X)) (β.app (op Y))
      ((R.map (X.baseChangeProdIso Y u).inv.op).comp (γ.app (op (X.prod Y))))) :
    (q.cell B B').Maps (p.cell A A') (f.pull α) (f'.pull β) ((f.prod f').pull γ) := by
  have hbc := q.cell_along (A := B) (B := B') p (SFT.bcProd u).inv α β γ h
  have hh := (p.cell_naturality f.hom f'.hom).comp hbc
  rw [pull_eq α, pull_eq β, pull_eq γ, prod_hom, bchProdIso_inv, Cell.pull_comp,
    Cx.comp_eq, Cx.Hom.comp_assoc]
  exact hh

end Along
end OAI.NumberTheory.Transcendence.Cell
