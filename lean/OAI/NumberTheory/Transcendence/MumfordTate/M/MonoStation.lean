module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPairing
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-!
# Modeling an endpoint

A `Host` fixes coefficients in the complex numbers and the model of
the constant total scheme over that coefficient field. A `Station`
is a modeled endpoint on it. We model the spaces and pairs needed
for the pairing, with their cohomology identifications.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily

open Betti Set Function Topology

variable {F : Farm} (G : TameFamily F) {k : Type} [Field k] (s : k →+* ℂ)

structure Host where
  u : Sp k ⟶ Sp ℚ
  X : SchFT k
  cart : SFT.Cart u X G.S
  pt_eq : u.pt (Sp.pt s) = ratCx := by exact Subsingleton.elim ..

abbrev hostRat : G.Host (algebraMap ℚ ℂ) where
  u := 𝟙 _
  X := G.S
  cart := .id _

def hostBC [Algebra ℚ k] : G.Host s where
  u := Sp.map (algebraMap ℚ k)
  X := G.S.baseChange _
  cart := G.S.cart _

variable {G s}

namespace Host

variable (B : G.Host s)

abbrev fieldPoint : C(B.X.pt (Sp.pt s),G.total) :=
  B.cart.an B.pt_eq

lemma homeo : IsHomeomorph B.fieldPoint :=
  (B.cart.pb.anHomeomorph B.pt_eq).isHomeomorph

lemma fieldPoint_rat : G.hostRat.fieldPoint = .id G.total :=
  ContinuousMap.ext fun x => Subtype.ext (Scheme.pt.pt_id x.1)

abbrev p := B.cart.hom ≫ G.p.hom

lemma field_locus (U : F.X.X.Opens) (x : B.X.pt (Sp.pt s)) :
    B.fieldPoint x ∈ G.locus U ↔ B.p x.1.support ∈ U :=
  G.mem_locus U _

end Host

structure Station (s : k →+* ℂ) (K : Cube (Fin F.n) ⥤ SchFT k)
    (a : G.good) where
  frame : G.Frame K
  eqn : frame.g (Sp.pt s) = a

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k} {a : G.good}
    (z : Station s K a) (B : G.Host s)

abbrev Y := z.frame.main

abbrev point : C(z.Y.pt (Sp.pt s), G.Y a) := z.frame.point z.eqn

lemma homeo : IsHomeomorph z.point :=
  z.frame.slice.homeo z.eqn

def arrow : z.Y ⟶ B.X where
  hom := B.cart.pb.lift z.frame.slice.map z.Y.π (Subsingleton.elim ..)
  over := B.cart.pb.lift_snd ..

@[reassoc]
lemma arrow_hom :
    (z.arrow B).hom ≫ B.cart.hom = z.frame.slice.map :=
  B.cart.pb.lift_fst ..

lemma arrow_an :
    B.fieldPoint.comp ((z.arrow B).an (Sp.pt s)) =
      (subVal (G.Y a)).comp z.point := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change B.cart.hom.pt ((z.arrow B).hom.pt x.1) = z.frame.slice.map.pt x.1
  rw [← Scheme.pt.pt_comp,arrow_hom]

abbrev p := z.frame.slice.p

lemma arrow_p : (z.arrow B).hom ≫ B.p = z.p :=
  z.arrow_hom_assoc B _

lemma smooth : Smooth z.Y.π := z.frame.slice.smooth
lemma dim (x) : z.Y.π.rdim x = F.r := z.frame.slice.dim _

open Limits

lemma affine_p : IsAffineHom z.p := by
  rw [← prod.lift_snd z.Y.π z.p]
  have : IsClosedImmersion (prod.lift z.Y.π z.p) := z.frame.slice.closed
  have : IsAffineHom (prod.snd : Sp k ⨯ F.X.X ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' ..) (by infer_instance)
  infer_instance

open PSpace

lemma base_closed {X : SchFT k} (r : X.X ⟶ F.X.X)
    (f : z.Y ⟶ X) (hp : f.hom ≫ r = z.p) :
    IsClosedImmersion f.hom := by
  have : IsSeparated (prod.lift X.π r) :=
    @IsSeparated.of_comp _ _ _ _ prod.fst (by rw [prod.lift_fst]; infer_instance)
  have : IsClosedImmersion (f.hom ≫ prod.lift X.π r) := by
    rw [prod.comp_lift, f.over,hp]; exact z.frame.slice.closed
  exact .of_comp _ (prod.lift X.π r)

/-- Projective embedding through total. -/
lemma projective_map :
    ∃ (ι : Type) (_ : Finite ι) (e : B.X ⟶ rel ι (Sp k)),
      IsClosedImmersion (z.arrow B ≫ e).hom := by
  obtain ⟨ι,_,e,he⟩ := (isProjective_iff_rel _).mp F.projective
  let c := F.X.cart B.u
  let r := relCart ι B.u
  let j := B.cart.liftMap c G.p
  let i := c.liftMap r e
  have : IsClosedImmersion i.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (c.comm_liftMap r e).pb he
  have : IsClosedImmersion (z.arrow B ≫ j).hom :=
    z.base_closed c.hom _ (by
      rw [SFT.comp_hom,Category.assoc,B.cart.liftMap_hom]
      exact z.arrow_p B)
  refine ⟨ι,inferInstance,j ≫ i,?_⟩
  rw [← Category.assoc, SFT.comp_hom]
  infer_instance

lemma proper : IsProper z.Y.π := by
  let : CharZero k :=
    ⟨fun i j h => by simpa using congrArg s h⟩
  obtain ⟨ι,_,e,he⟩ := z.projective_map (G.hostBC s)
  have : IsProjective z.Y.π :=
    (isProjective_iff_rel _).mpr ⟨ι, inferInstance, _,he⟩
  exact IsProjective.isProper _

end Station

/-! ### Modeling open loci -/

namespace Localize

variable {X : SchFT k} {T : Type} [TopologicalSpace T] {u : Set T}
    (f : C(X.pt (Sp.pt s),T)) {U : X.X.Opens}
    (h : ∀ x : X.pt (Sp.pt s), f x ∈ u ↔ x.1.support ∈ U)

include h in
lemma footprint : f ⁻¹' u = Set.range ((X.openImm U).an (Sp.pt s)) := by
  rw [SFT.Hom.range_an,SFT.openImm_hom,Scheme.Opens.range_ι]
  exact ext h

abbrev cut : C((X.openSub U).pt (Sp.pt s), u) :=
  Edge.bd ((X.openImm U).an (Sp.pt s)) f (footprint f h).ge

lemma homeo (hf : IsHomeomorph f) : IsHomeomorph (cut f h) :=
  Edge.bd_homeo _ _ _ ((X.openImm U).isEmbedding_an (Sp.pt s)) hf (footprint f h)

end Localize

namespace Host

variable (B : G.Host s) (U : F.X.X.Opens)

abbrev piece := B.X.openSub (B.p ⁻¹ᵁ U)
abbrev inc : B.piece U ⟶ B.X := B.X.openImm _

def piecePoint : C((B.piece U).pt (Sp.pt s),G.locus U) :=
  Localize.cut B.fieldPoint (B.field_locus U)

lemma piece_homeo : IsHomeomorph (B.piecePoint U) :=
  Localize.homeo _ (B.field_locus U) B.homeo

end Host

/-- The piece of a fiber over the chosen open. -/
abbrev patch (G : TameFamily F) (a : G.good) (U : F.X.X.Opens) :=
  HGap.piece (G.Y a) (G.locus U)

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k} {a : G.good}
    (z : Station s K a) (B : G.Host s) (U : F.X.X.Opens)

lemma point_locus (x : z.Y.pt (Sp.pt s)) :
    z.point x ∈ G.patch a U ↔ z.p x.1.support ∈ U :=
  z.frame.slice.mem_locus U x.1

abbrev piece := z.Y.openSub (z.p ⁻¹ᵁ U)
abbrev inc : z.piece U ⟶ z.Y := z.Y.openImm _

lemma piece_smooth : Smooth (z.piece U).π := by
  rw [← (z.inc U).over]; have := z.smooth; infer_instance

lemma piece_dim (x) : (z.piece U).π.rdim x = F.r := by
  have := z.smooth
  rw [← (z.inc U).over,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,z.dim,zero_add]

def piecePoint : C((z.piece U).pt (Sp.pt s),G.patch a U) :=
  Localize.cut z.point (z.point_locus U)

lemma piece_homeo : IsHomeomorph (z.piecePoint U) :=
  Localize.homeo _ (z.point_locus U) z.homeo

def arrowPiece : z.piece U ⟶ B.piece U :=
  (z.arrow B).openSub _ _ (by rw [← Scheme.Hom.comp_preimage,z.arrow_p])

lemma arrowPiece_inc :
    z.arrowPiece B U ≫ B.inc U = z.inc U ≫ z.arrow B :=
  SFT.Hom.openSub_imm ..

lemma arrowPiece_an :
    (B.piecePoint U).comp ((z.arrowPiece B U).an (Sp.pt s)) =
      (HGap.atPiece (G.Y a) (G.locus U)).comp (z.piecePoint U) := by
  have eq := congrArg (fun f => B.fieldPoint.comp f)
    (SFT.an_comm (Sp.pt s) (z.arrowPiece_inc B U))
  rw [← ContinuousMap.comp_assoc,← ContinuousMap.comp_assoc,z.arrow_an] at eq
  exact ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun eq x)

abbrev o := z.inc F.W
abbrev j := z.frame.j

lemma pdPair : SFT.PDPair z.j z.o F.r where
  closed := inferInstance
  openImm := inferInstance
  range := by
    ext x
    rw [o,inc,SFT.openImm_hom,Scheme.Opens.range_ι,mem_compl_iff,j,z.frame.range_j,not_not]
    rfl
  proper := z.proper
  smooth := z.piece_smooth _
  dim := z.piece_dim _

/-! ### Affine vanishing and surjection -/

lemma affine : IsAffine (z.piece F.U).X := by
  have := z.affine_p
  exact IsAffineOpen.preimage F.affine z.p

end Station

lemma homeo_patch (a : G.good) (U : F.X.X.Opens) :
    Nonempty (G.partY U a ≃ₜ G.patch a U) := by
  let f (x : G.partY U a) : G.patch a U := ⟨⟨_,x.2⟩,mem_range_self x.1⟩
  suffices h : IsHomeomorph f from ⟨h.homeomorph _⟩
  rw [isHomeomorph_iff_isEmbedding_surjective]
  constructor
  · apply (IsEmbedding.of_comp_iff .subtypeVal).mp
    apply (IsEmbedding.of_comp_iff .subtypeVal).mp
    exact (G.embedding_locIn U).isEmbedding.comp .subtypeVal
  · intro y
    obtain ⟨x,e⟩ := y.2
    change G.locIn U x = y.1.1 at e
    exact ⟨⟨x,mem_preimage.mpr (e.symm ▸ y.1.2)⟩,Subtype.ext (Subtype.ext e)⟩

lemma Station.surject {K : Cube (Fin F.n) ⥤ SchFT k} {a : G.good}
    (z : Station s K a) (wl : WeakLefschetz.Affine) :
    Surjective (G.ontoAffine ℚ F.d ∘ₗ G.save ℚ a) := by
  have := z.piece_smooth F.U
  have := z.affine
  have := wl s (z.piece F.U) F.d (fun x => by rw [z.piece_dim]; simp [Farm.d])
  apply G.ontoAffine_surjective
  let e := (homeo_patch a F.U).some.trans ((z.piece_homeo F.U).homeomorph _).symm
  exact (pullH_bijective ℚ ⟨e,e.continuous⟩ e.isHomeomorph F.d).2.subsingleton

/-! ### Encodings in model cohomology -/

namespace Host

variable (B : G.Host s) (R : Type) [Field R]

abbrev abs (i : ℤ) := pullH R B.fieldPoint i

lemma abs_bijective (i : ℤ) : Bijective (B.abs R i) :=
  pullH_bijective _ _ B.homeo _

lemma abs_rat (i : ℤ) : G.hostRat.abs R i = LinearMap.id := by
  unfold abs
  rw [fieldPoint_rat,pullH_id]

lemma piece_gap (d : G.Dial R) :
    HGap R F.r F.d ((B.piece F.W).pt (Sp.pt s)) :=
  d.gap.transfer (B.piecePoint F.W) (fun _ =>
    (pullH_bijective _ _ (B.piece_homeo F.W) _).2)

end Host

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k} {a : G.good}
    (z : Station s K a) (B : G.Host s) (R : Type) [Field R]

abbrev abs (i : ℤ) := pullH R z.point i

lemma abs_bijective (i : ℤ) : Bijective (z.abs R i) :=
  pullH_bijective _ _ z.homeo _

lemma pull_abs (i : ℤ) (x) :
    pullH R ((z.arrow B).an (Sp.pt s)) i (B.abs R i x) =
      z.abs R i (pullH R (subVal (G.Y a)) i x) := by
  rw [Host.abs,abs,← pullH_comp_apply,z.arrow_an,pullH_comp_apply]

abbrev view : G.Van R a →ₗ[R] relCohom R ((z.arrow B).an (Sp.pt s)) F.d :=
  relPullH R _ _ _ _ (z.arrow_an B) _

lemma view_bijective : Bijective (z.view B R) :=
  relPullH_bijective _ _ _ _ _ _ (B.abs_bijective R) (z.abs_bijective R) _

lemma view_δ (x) :
    z.view B R (G.δ R a x) = δH R _ F.up (z.abs R _ x) :=
  relPullH_δH ..

lemma abs_save (e) :
    B.abs R F.d (G.save R a e) = πH R _ _ (z.view B R e) :=
  (πH_relPullH ..).symm

lemma view_castVan (L : Type) [Field L] [Algebra R L] (e) :
    z.view B L (G.castVan R L a e) = relExtendH R L _ _ (z.view B R e) :=
  (relExtendH_relPullH ..).symm

abbrev edge : G.Inp R a →ₗ[R] relCohom R (z.j.an (Sp.pt s)) F.r :=
  Edge.pull _ _ _ _ (z.frame.maps_bd z.eqn)

lemma edge_bijective : Bijective (z.edge R) :=
  Edge.pull_bijective _ _ _ _ _ (z.j.isEmbedding_an (Sp.pt s)) z.homeo (z.frame.range_bd z.eqn)

lemma abs_root (c) :
    z.abs R F.r (G.rootMap R a c) = πH R _ _ (z.edge R c) :=
  (πH_relPullH ..).symm

lemma edge_castInp (L : Type) [Field L] [Algebra R L] (c) :
    z.edge L (G.castInp R L a c) = relExtendH R L _ _ (z.edge R c) :=
  (relExtendH_relPullH ..).symm

lemma view_send (c) :
    z.view B R (G.send R a c) = δH R _ F.up (πH R _ _ (z.edge R c)) := by
  rw [send,LinearMap.comp_apply,view_δ,abs_root]

variable {R}

abbrev access (d : G.Dial R) :
    G.Van R a →ₗ[R] cohom R ((z.piece F.W).pt (Sp.pt s)) F.r :=
  pullH R (z.piecePoint F.W) _ ∘ₗ d.enter a

lemma δ_access (d : G.Dial R) (e) :
    δH R ((z.arrowPiece B F.W).an (Sp.pt s)) F.up (z.access d e) =
      relPullH R _ _ _ _ (SFT.an_comm _ (z.arrowPiece_inc B F.W)) _ (z.view B R e) := by
  erw [access,LinearMap.comp_apply,← relPullH_δH R _ _ _ _ (z.arrowPiece_an B F.W),
    Dial.enter,d.gap.δ_arrival,HGap.res,view,relPullH_comp_apply,relPullH_comp_apply]
  rfl

lemma abs_pairTop [SupportProducts]
    (p : SupportPair (z.j.an (Sp.pt s)) (z.o.an (Sp.pt s))) (ha : G.Regular a)
    (d : G.Dial R) (c e) :
    z.abs R F.top (d.pairTop a c e) =
      πH R _ _ (supportCup _ (z.o.an (Sp.pt s)) F.middle (z.access d e) (z.edge R c)) := by
  erw [access,LinearMap.comp_apply,edge,Edge.pull,← p.relPullH_supportCup F.middle ha _ _ _ _ rfl,
    πH_relPullH]
  rfl

end Station

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily
