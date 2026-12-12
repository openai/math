module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeOrigin
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeAlong
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PairSpec
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.Point.SupportInf
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# A boundary for a cube and the map from relative to cubical cohomology

Including compatibilities with evaluation and base change.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cube

open Set Cell Betti
open FreeAbelianGroup (of)

variable {ι : Type} {S T : Scheme.{0}}

/-- Scheme-level boundary for a closed cube. -/
structure Panel (X : Cube ι ⥤ SFT S) where
  D : SFT S
  j : D ⟶ X.obj empty
  closed : IsClosedImmersion j.hom
  factors : Factors X j
  range_eq : range j.hom = ⋃ i, range (X.map (stop (one i))).hom

attribute [instance] Panel.closed

variable {X : Cube ι ⥤ SFT S} {Y : Cube ι ⥤ SFT T} {u : S ⟶ T}

lemma exists_panel [Finite ι]
    (h : ∀ i, IsClosedImmersion (X.map (stop (one i))).hom) : Nonempty (Panel X) := by
  let D i := (X.map (stop (one i))).hom.ker
  refine ⟨⟨_, (X.obj empty).closedImm (iInf D), inferInstance,
    fun i => ⟨_, SFT.Hom.closedLift_imm _ _ (iInf_le D i)⟩, ?_⟩⟩
  rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι]
  ext x
  refine (Scheme.IdealSheafData.mem_support_iInf D x).trans
    ((exists_congr fun i => ?_).trans mem_iUnion.symm)
  change x ∈ (_ : Set _) ↔ _
  dsimp [D]
  rw [Scheme.Hom.support_ker, IsClosed.closure_eq]
  exact (X.map (stop (one i))).hom.isClosedEmbedding.isClosed_range

namespace Panel

instance (P : Panel X) : Mono P.j :=
  (SFT.forget S).mono_of_mono_map (by change Mono P.j.hom; infer_instance)

abbrev cellMap [LinearOrder ι] [Fintype ι] (P : Panel X) :=
  toPair X P.j P.factors

private lemma cart_range {A B : SFT S} {A' B' : SFT T}
    {a : SFT.Cart u A A'} {b : SFT.Cart u B B'}
    {f : A ⟶ B} {g : A' ⟶ B'} (h : a.Comm b f g) :
    Set.range f.hom = b.hom ⁻¹' Set.range g.hom := by
  simpa using Scheme.image_preimage_eq_of_isPullback h.pb Set.univ

variable (P : Panel Y) (c : SFT.CartNat u X Y)

/-- Base change. -/
def bc : Panel X where
  D := P.D.baseChange u
  j := (P.D.cart u).liftMap (c.app empty) P.j
  closed := MorphismProperty.of_isPullback
    ((P.D.cart u).comm_liftMap (c.app empty) P.j).pb P.closed
  factors i := by
    obtain ⟨f,e⟩ := P.factors i
    exact ⟨(c.app (one i)).liftMap (P.D.cart u) f, by
      rw [SFT.Cart.liftMap_comp,e,(c.comm _).liftMap_eq]⟩
  range_eq := by
    rw [cart_range ((P.D.cart u).comm_liftMap ..), P.range_eq, preimage_iUnion]
    exact iUnion_congr fun _ => (cart_range (c.comm _)).symm

abbrev cart : SFT.Cart u (P.bc c).D P.D := P.D.cart u

lemma comm : (P.cart c).Comm (c.app empty) (P.bc c).j P.j :=
  (P.D.cart u).comm_liftMap ..


private lemma left :
    (Along.pairCart _ _ _ _ (P.comm c)).base.Spot (.inl ()) (.inl ())
      (of (P.cart c).hom) :=
  Along.cone_base_spot_inl _ (Along.single_base_spot ..)

private lemma right :
    (Along.pairCart _ _ _ _ (P.comm c)).base.Spot (.inr ()) (.inr ())
      (of (c.app empty).hom) :=
  Along.cone_base_spot_inr _ (Along.single_base_spot ..)

variable [LinearOrder ι] [Fintype ι]

lemma along_comm :
    (along c).Comm (Along.pairCart _ _ _ _ (P.comm c)) (P.bc c).cellMap P.cellMap := by
  rw [Along.comm_iff_base]
  ext a j
  rw [(along_base_spot c a).post]
  rcases j with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · rw [(P.left c).pre]
    change (c.app a).CommZ (P.cart c)
      ((P.bc c).cellMap.f a (.inl ())) (P.cellMap.f a (.inl ()))
    unfold cellMap
    induction a using empty_or_punct with
    | he =>
      rw [toPair_empty_inl, toPair_empty_inl]
      exact SFT.Cart.commZ_zero ..
    | hp a =>
      obtain ⟨f,e⟩ := P.factors.all a
      have e' : (c.app a.1).liftMap (P.cart c) f ≫ (P.bc c).j = X.map (stop a.1) := by
        rw [← (P.comm c).liftMap_eq, SFT.Cart.liftMap_comp,e,(c.comm _).liftMap_eq]
      rw [toPair_inl _ _ _ a _ e', toPair_inl _ _ _ a _ e]
      exact ((c.app a.1).comm_liftMap (P.cart c) f).commZ.zsmul _
  · rw [(P.right c).pre]
    change (c.app a).CommZ (c.app empty)
      ((P.bc c).cellMap.f a (.inr ())) (P.cellMap.f a (.inr ()))
    unfold cellMap
    induction a using empty_or_punct with
    | he =>
      rw [toPair_empty_inr, toPair_empty_inr]
      exact (c.app empty).comm_id.commZ
    | hp a =>
      rw [toPair_inr, toPair_inr]
      exact SFT.Cart.commZ_zero ..

/-! ## Cubulation -/

variable (R : Type) [Ring R] (i : ℤ)
    (G : SFT T ⥤ TopCat.{0})

/-- Map relative classes into the cube. -/
def packS : relCohom R (G.map P.j).hom i →ₗ[R] (cell Y).HS G R i :=
  pullS G R i P.cellMap ∘ₗ (pairS G R i P.j).symm.toLinearMap

lemma packS_pairS (x) :
    P.packS R i G (pairS G R i P.j x) = pullS G R i P.cellMap x :=
  congrArg _ ((pairS G R i P.j).symm_apply_apply x)

lemma natS_packS {F : SFT T ⥤ TopCat.{0}} (τ : F ⟶ G) (x) :
    (cell Y).natS R i τ (P.packS R i G x) =
      P.packS R i F (relPullH R _ _
        (τ.app (Y.obj empty)).hom (τ.app P.D).hom
        (congrArg TopCat.Hom.hom (τ.naturality P.j)) i x) := by
  obtain ⟨x,rfl⟩ := (pairS G R i P.j).surjective x
  rw [← pairS_natS, packS_pairS, packS_pairS, pullS_natS]

abbrev pack (t : T.pt ℂ) : relCohom R (P.j.an t) i →ₗ[R] (cell Y).HB t R i :=
  P.packS R i (SFT.anFunctor t)

lemma pack_pairB (t : T.pt ℂ) (x) :
    P.pack R i t (pairB t R i P.j x) = pullB t R i P.cellMap x :=
  P.packS_pairS ..

lemma pullB_pack {s : S.pt ℂ} {t : T.pt ℂ} (h : u.pt s = t) (x) :
    (along c).pullB R i h (P.pack R i t x) =
      (P.bc c).pack R i s (relPullH R _ _
        ((c.app empty).an h) ((P.cart c).an h) ((P.comm c).an h) i x) := by
  obtain ⟨x,rfl⟩ := (pairB t R i P.j).surjective x
  rw [← Along.pairB_pullB_cart R i h _ _ _ _ (P.comm c), pack_pairB, pack_pairB,
    (P.along_comm c).pullB R i h]

lemma postS_packS {R' : Type} [Ring R'] (f : R →+ R') (x) :
    (cell Y).postS G i f (P.packS R i G x) =
      P.packS R' i G ((relPost _ f).H i x) := by
  obtain ⟨x,rfl⟩ := (pairS G R i P.j).surjective x
  rw [← pairS_postS, packS_pairS, packS_pairS, postS_pullS]

lemma origin_packS (x) :
    singleS G R i _ (pullS G R i (fromOrigin Y) (P.packS R i G x)) =
      πH R _ i x := by
  obtain ⟨x,rfl⟩ := (pairS G R i P.j).surjective x
  rw [πH_pairS, packS_pairS, ← pullS_comp_apply, cellMap, fromOrigin_toPair]

lemma origin_pack (t : T.pt ℂ) (x) :
    singleB t R i _ (pullB t R i (fromOrigin Y) (P.pack R i t x)) = πH R _ i x :=
  P.origin_packS ..

lemma pack_bijective [BettiPair] {K : Type} [Field K] (s : (Sp K).pt ℂ)
    {Y : Cube ι ⥤ SchFT K} (Q : Panel Y)
    (cart : IsCartesian Y)
    (closed : ∀ i, IsClosedImmersion (Y.map (stop (one i))).hom) :
    Function.Bijective (Q.pack R i s) := by
  change Function.Bijective (pullB s R i Q.cellMap ∘ (pairB s R i Q.j).symm)
  exact Function.Bijective.comp
    (BettiPair.qiso s Y Q.j Q.factors cart Q.closed closed Q.range_eq.le R i)
    (pairB s R i Q.j).symm.bijective

/-! ### Probe -/

variable {Z : Type} [TopologicalSpace Z] (e : C(Z,T.pt ℂ)) (z : Z) {t : T.pt ℂ}

abbrev insertB (h : e z = t) (A : SFT T) : C(A.pt t,(SFT.anProbe e).obj A) :=
  ((SpaceOver.ev e z h).app ((SFT.anOver T).obj A)).hom

lemma evB_packS (h : e z = t) (x) :
    (cell Y).evB R i e z h (P.packS R i (SFT.anProbe e) x) =
      P.pack R i t (relPullH R _ ((SFT.anProbe e).map P.j).hom
        (insertB e z h _) (insertB e z h _) rfl i x) :=
  P.natS_packS R i _ (F := SFT.anFunctor t)
    (Functor.whiskerLeft _ (SpaceOver.ev e z h)) x

end Panel

end OAI.NumberTheory.Transcendence.Cube
