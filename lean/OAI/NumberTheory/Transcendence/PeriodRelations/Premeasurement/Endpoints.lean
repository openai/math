module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.VanishingCycles
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFiber
import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
import OAI.NumberTheory.Transcendence.Geo.PD.An
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# A modeled endpoint

Port of `One/M/Mono`: Station, Fiber, start of Machine.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open MumfordTate.M hiding Farm

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

section
open CategoryTheory AlgebraicGeometry

namespace Orchard

open Betti Set Function Topology

variable {F : Farm ζ} (G : Orchard F)

/-- Here model over the same ground field, so this is just a tautological
choice; allowing another model for flexibility in porting. -/
structure Host where
  X : SchFT k₀
  cart : SFT.Cart (𝟙 _) X G.S

abbrev host : G.Host where
  X := G.S
  cart := .id _

abbrev mainPt (ζ : k₀ →+* ℂ) : Scheme.Hom.An (𝟙 (Sp k₀)) (Sp.pt ζ) :=
  ⟨(Sp.pt ζ), Scheme.pt.pt_id _⟩

variable {G}

namespace Host

variable (B : G.Host)

abbrev fieldPoint : C(B.X.pt (Sp.pt ζ),G.total) :=
  B.cart.an (Scheme.pt.pt_id (Sp.pt ζ))

lemma homeo : IsHomeomorph B.fieldPoint :=
  (B.cart.pb.anHomeomorph (Scheme.pt.pt_id (Sp.pt ζ))).isHomeomorph

lemma fieldPoint_host : G.host.fieldPoint = .id G.total :=
  ContinuousMap.ext fun x => Subtype.ext (Scheme.pt.pt_id x.1)

abbrev p := B.cart.hom ≫ G.p.hom

lemma field_locus (U : F.X.X.Opens) (x : B.X.pt (Sp.pt ζ)) :
    B.fieldPoint x ∈ G.locus U ↔ B.p x.1.support ∈ U :=
  G.mem_locus U _

end Host

structure Station (K : Cube (Fin F.n) ⥤ SchFT k₀)
    (a : G.good) where
  frame : G.Frame (𝟙 _) K
  eqn : frame.g (mainPt ζ) = a

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k₀} {a : G.good}
    (z : Station K a) (B : G.Host)

abbrev Y := z.frame.main

abbrev point : C(z.Y.pt (Sp.pt ζ), G.Y a) := z.frame.point z.eqn

lemma homeo : IsHomeomorph z.point :=
  z.frame.slice.homeo z.eqn

def arrow : z.Y ⟶ B.X where
  hom := B.cart.pb.lift z.frame.slice.map z.Y.π z.frame.slice.over
  over := B.cart.pb.lift_snd ..

@[reassoc]
lemma arrow_hom :
    (z.arrow B).hom ≫ B.cart.hom = z.frame.slice.map :=
  B.cart.pb.lift_fst ..

lemma arrow_an :
    B.fieldPoint.comp ((z.arrow B).an (Sp.pt ζ)) =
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
  have : IsAffineHom (prod.snd : Sp k₀ ⨯ F.X.X ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasBinaryProduct' ..) (by infer_instance)
  infer_instance

open PSpace

lemma base_closed {X : SchFT k₀} (r : X.X ⟶ F.X.X)
    (f : z.Y ⟶ X) (hp : f.hom ≫ r = z.p) :
    IsClosedImmersion f.hom := by
  have : IsSeparated (prod.lift X.π r) :=
    @IsSeparated.of_comp _ _ _ _ prod.fst (by rw [prod.lift_fst]; infer_instance)
  have : IsClosedImmersion (f.hom ≫ prod.lift X.π r) := by
    rw [prod.comp_lift, f.over,hp]; exact z.frame.slice.closed
  exact .of_comp _ (prod.lift X.π r)

/-- Projective embedding through total. -/
lemma projective_map :
    ∃ (ι : Type) (_ : Finite ι) (e : B.X ⟶ rel ι (Sp k₀)),
      IsClosedImmersion (z.arrow B ≫ e).hom := by
  obtain ⟨ι,_,e,he⟩ := (isProjective_iff_rel _).mp F.projective
  let c := F.X.cart (𝟙 (Sp k₀))
  let r := relCart ι (𝟙 (Sp k₀))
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
  obtain ⟨ι,_,e,he⟩ := z.projective_map G.host
  have : IsProjective z.Y.π :=
    (isProjective_iff_rel _).mpr ⟨ι, inferInstance, _,he⟩
  exact IsProjective.isProper _

end Station

/-! ### Modeling open loci -/

namespace Host

variable (B : G.Host) (U : F.X.X.Opens)

abbrev piece := B.X.openSub (B.p ⁻¹ᵁ U)
abbrev inc : B.piece U ⟶ B.X := B.X.openImm _

def piecePoint : C((B.piece U).pt (Sp.pt ζ),G.locus U) :=
  MumfordTate.M.TameFamily.Localize.cut B.fieldPoint (B.field_locus U)

lemma piece_homeo : IsHomeomorph (B.piecePoint U) :=
  MumfordTate.M.TameFamily.Localize.homeo _ (B.field_locus U) B.homeo

end Host

/-- The piece of a fiber over the chosen open. -/
abbrev patch (G : Orchard F) (a : G.good) (U : F.X.X.Opens) :=
  HGap.piece (G.Y a) (G.locus U)

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k₀} {a : G.good}
    (z : Station K a) (B : G.Host) (U : F.X.X.Opens)

lemma point_locus (x : z.Y.pt (Sp.pt ζ)) :
    z.point x ∈ G.patch a U ↔ z.p x.1.support ∈ U :=
  z.frame.slice.mem_locus z.eqn U x

abbrev piece := z.Y.openSub (z.p ⁻¹ᵁ U)
abbrev inc : z.piece U ⟶ z.Y := z.Y.openImm _

lemma piece_smooth : Smooth (z.piece U).π := by
  rw [← (z.inc U).over]; have := z.smooth; infer_instance

lemma piece_dim (x) : (z.piece U).π.rdim x = F.r := by
  have := z.smooth
  rw [← (z.inc U).over,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,z.dim,zero_add]

def piecePoint : C((z.piece U).pt (Sp.pt ζ),G.patch a U) :=
  MumfordTate.M.TameFamily.Localize.cut z.point (z.point_locus U)

lemma piece_homeo : IsHomeomorph (z.piecePoint U) :=
  MumfordTate.M.TameFamily.Localize.homeo _ (z.point_locus U) z.homeo

def arrowPiece : z.piece U ⟶ B.piece U :=
  (z.arrow B).openSub _ _ (by rw [← Scheme.Hom.comp_preimage,z.arrow_p])

lemma arrowPiece_inc :
    z.arrowPiece B U ≫ B.inc U = z.inc U ≫ z.arrow B :=
  SFT.Hom.openSub_imm ..

lemma arrowPiece_an :
    (B.piecePoint U).comp ((z.arrowPiece B U).an (Sp.pt ζ)) =
      (HGap.atPiece (G.Y a) (G.locus U)).comp (z.piecePoint U) := by
  have eq := congrArg (fun f => B.fieldPoint.comp f)
    (SFT.an_comm (Sp.pt ζ) (z.arrowPiece_inc B U))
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

lemma Station.surject {K : Cube (Fin F.n) ⥤ SchFT k₀} {a : G.good}
    (z : Station K a) (wl : WeakLefschetz.Affine) :
    Surjective (G.ontoAffine ℚ F.d ∘ₗ G.save ℚ a) := by
  have := z.piece_smooth F.U
  have := z.affine
  have := wl ζ (z.piece F.U) F.d (fun x => by rw [z.piece_dim]; simp [Farm.d])
  apply G.ontoAffine_surjective
  let e := (homeo_patch a F.U).some.trans ((z.piece_homeo F.U).homeomorph _).symm
  exact (pullH_bijective ℚ ⟨e,e.continuous⟩ e.isHomeomorph F.d).2.subsingleton

/-! ### Encodings in model cohomology -/

namespace Host

variable (B : G.Host) (R : Type) [Field R]

abbrev abs (i : ℤ) := pullH R B.fieldPoint i

lemma abs_bijective (i : ℤ) : Bijective (B.abs R i) :=
  pullH_bijective _ _ B.homeo _

lemma abs_host (i : ℤ) : G.host.abs R i = LinearMap.id := by
  unfold abs
  rw [fieldPoint_host,pullH_id]

lemma piece_gap (d : G.Dial R) :
    HGap R F.r F.d ((B.piece F.W).pt (Sp.pt ζ)) :=
  d.gap.transfer (B.piecePoint F.W) (fun _ =>
    (pullH_bijective _ _ (B.piece_homeo F.W) _).2)

end Host

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k₀} {a : G.good}
    (z : Station K a) (B : G.Host) (R : Type) [Field R]

abbrev abs (i : ℤ) := pullH R z.point i

lemma abs_bijective (i : ℤ) : Bijective (z.abs R i) :=
  pullH_bijective _ _ z.homeo _

lemma pull_abs (i : ℤ) (x) :
    pullH R ((z.arrow B).an (Sp.pt ζ)) i (B.abs R i x) =
      z.abs R i (pullH R (subVal (G.Y a)) i x) := by
  rw [Host.abs,abs,← pullH_comp_apply,z.arrow_an,pullH_comp_apply]

abbrev view : G.Van R a →ₗ[R] relCohom R ((z.arrow B).an (Sp.pt ζ)) F.d :=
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

abbrev edge : G.Inp R a →ₗ[R] relCohom R (z.j.an (Sp.pt ζ)) F.r :=
  MumfordTate.M.TameFamily.Edge.pull _ _ _ _ (z.frame.maps_bd z.eqn)

lemma edge_bijective : Bijective (z.edge R) :=
  MumfordTate.M.TameFamily.Edge.pull_bijective _ _ _ _ _ (z.j.isEmbedding_an (Sp.pt ζ)) z.homeo (z.frame.range_bd z.eqn)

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
    G.Van R a →ₗ[R] cohom R ((z.piece F.W).pt (Sp.pt ζ)) F.r :=
  pullH R (z.piecePoint F.W) _ ∘ₗ d.enter a

lemma δ_access (d : G.Dial R) (e) :
    δH R ((z.arrowPiece B F.W).an (Sp.pt ζ)) F.up (z.access d e) =
      relPullH R _ _ _ _ (SFT.an_comm _ (z.arrowPiece_inc B F.W)) _ (z.view B R e) := by
  erw [access,LinearMap.comp_apply,← relPullH_δH R _ _ _ _ (z.arrowPiece_an B F.W),
    Dial.enter,d.gap.δ_arrival,HGap.res,view,relPullH_comp_apply,relPullH_comp_apply]
  rfl

lemma abs_pairTop [SupportProducts]
    (p : SupportPair (z.j.an (Sp.pt ζ)) (z.o.an (Sp.pt ζ))) (ha : G.Regular a)
    (d : G.Dial R) (c e) :
    z.abs R F.top (d.pairTop a c e) =
      πH R _ _ (supportCup _ (z.o.an (Sp.pt ζ)) F.middle (z.access d e) (z.edge R c)) := by
  erw [access,LinearMap.comp_apply,edge,MumfordTate.M.TameFamily.Edge.pull,← p.relPullH_supportCup F.middle ha _ _ _ _ rfl,
    πH_relPullH]
  rfl

end Station

end Orchard
end

section
open CategoryTheory AlgebraicGeometry

namespace Orchard

open Betti Function

variable {F : Farm ζ} {G : Orchard F}
    {K : Cube (Fin F.n) ⥤ SchFT k₀} {a : G.good}

namespace Station

variable (z : Station K a) (B : G.Host)

lemma connected : ConnectedSpace (z.Y.pt (Sp.pt ζ)) := by
  have := G.connected a
  exact (z.homeo.homeomorph _).symm.surjective.connectedSpace
    (Homeomorph.continuous _)

lemma compact : CompactSpace (z.Y.pt (Sp.pt ζ)) := by
  have := z.proper
  exact z.Y.π.compactSpace_an _

lemma pureDim : Analytic.PureDim (z.Y.pt (Sp.pt ζ)) F.r := by
  have := z.smooth
  exact fun x => z.dim _ ▸ z.Y.π.hasDim_an x

lemma pull_low {i : ℤ} (hi : i < F.r) :
    Surjective (pullH ℚ ((z.arrow B).an (Sp.pt ζ)) i) := by
  intro y
  obtain ⟨y,rfl⟩ := (z.abs_bijective ℚ i).2 y
  obtain ⟨x,rfl⟩ := (G.low a hi).2 y
  exact ⟨_, z.pull_abs B ℚ i x⟩

lemma richImage (hr : RichRestriction) : RichImage ζ (z.arrow B) F.r := by
  obtain ⟨ι,_,e,he⟩ := z.projective_map B
  exact hr ζ _ e F.r z.smooth z.dim he

include z B

lemma rich (hr : RichRestriction) : G.Rich ℚ a := by
  intro y hy h
  apply (z.abs_bijective ℚ F.r).1
  rw [map_zero]
  apply (z.richImage B hr).middle (z.pull_low B (by omega))
  · obtain ⟨w,rfl⟩ := (exact_pullH_δH ℚ _ F.up y).mp hy
    exact ⟨_, z.pull_abs B ℚ F.r w⟩
  · rintro _ ⟨z',rfl⟩
    obtain ⟨x,rfl⟩ := (B.abs_bijective ℚ F.r).2 z'
    rw [z.pull_abs, cupH_comm, abs, ← pullH_cupH,
      h _ ((exact_pullH_δH ℚ _ F.up _).mpr ⟨x,rfl⟩), map_zero, smul_zero]

lemma nonzero (hr : RichRestriction) :
    ∃ x, pullH ℚ (subVal (G.Y a)) F.top x ≠ 0 := by
  have := z.connected
  obtain ⟨w,hw⟩ := (z.richImage B hr).top inferInstance
  obtain ⟨x,rfl⟩ := (B.abs_bijective ℚ F.top).2 w
  rw [z.pull_abs] at hw
  exact ⟨x, mt (fun e => by rw [e,map_zero]) hw⟩

omit B

variable [AnRegular]

lemma regular : G.Regular a :=
  G.regular ((z.Y.bettiRegular _).homeomorph (z.homeo.homeomorph _))
    ((z.frame.panel.D.bettiRegular _).homeomorph ((z.frame.bd_homeo z.eqn).homeomorph _))

variable [Poincare] (R : Type) [Field R]

lemma nonsingular : G.Nonsingular R a := by
  have := z.compact
  have t := isInverse_compact R (z.Y.bettiRegular _) z.pureDim
    (z.Y.mvFinite _) F.middle
  intro y h
  apply (z.abs_bijective R F.r).1
  rw [map_zero]
  apply t.bijective_right.1
  rw [map_zero]
  ext x
  obtain ⟨x,rfl⟩ := (z.abs_bijective R F.r).2 x
  simp only [LinearMap.flip_apply,LinearMap.compr₂_apply,LinearMap.zero_apply,
    abs,← pullH_cupH,h,map_zero]

lemma bij_scale (x : cohom R G.total F.top)
    (hx : pullH R (subVal (G.Y a)) F.top x ≠ 0) :
    Bijective (G.scale R x a) := by
  have := z.connected
  have := z.compact
  let t := compactTrace R (z.Y.pt (Sp.pt ζ)) F.r ∘ₗ z.abs R F.top
  have b : Bijective t :=
    (compactTrace_bijective R (z.Y.bettiRegular _) z.pureDim).comp (z.abs_bijective R F.top)
  apply (b.of_comp_iff' _).mp
  have e (r) : t (G.scale R x a r) = r * t (pullH R (subVal (G.Y a)) F.top x) := by
    rw [scale,LinearMap.toSpanSingleton_apply,map_smul,smul_eq_mul]
  rw [show t ∘ G.scale R x a = _ from funext e]
  exact mulRight_bijective₀ _ ((map_ne_zero_iff t b.1).mpr hx)

end Station

/-! ### Dials and base change -/

open Cell

variable [HBFinite]

lemma gap (G : Orchard F) (R : Type) [Field R] [Algebra ℚ R] (v : F.Vanish) :
    HGap R F.r F.d G.packet.marked := by
  have ss (i : ℤ) (h : F.r ≤ i) :
      Subsingleton (cohom R ((F.X.openSub F.W).pt (Sp.pt ζ)) i) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using (isBaseChange_extendH_pt ℚ R _ _ i).inductionOn with
    | tmul x => rw [(v i h).elim x 0,map_zero]
    | add _ _ t u => rw [t,u,add_zero]
    | smul _ _ t => rw [t,smul_zero]
  have hh : HGap R F.r F.d ((F.X.openSub F.W).pt (Sp.pt ζ)) :=
    ⟨F.up,ss _ le_rfl,ss _ (by have := F.up; omega)⟩
  have hh' := hh.transfer (G.locOut F.W) (fun i => (G.locOut_bijective R F.W_le_U i).2)
  let e := (G.partLocus F.W).symm
  exact hh'.transfer ⟨e,e.continuous⟩ (fun i => (pullH_bijective _ _ e.isHomeomorph i).2)

variable (z : Station K a) (B : G.Host)

include z B in
lemma Station.dials [AnRegular] [Poincare]
    (hr : RichRestriction) (v : F.Vanish) :
    ∃ d : G.Dial ℚ, ∃ f : G.Dial ℂ, d.Up f := by
  obtain ⟨x,hx⟩ := z.nonzero B hr
  refine ⟨⟨G.gap ℚ v,x,G.bij_all (z.bij_scale ℚ x hx)⟩,⟨G.gap ℂ v,
    extendH ℚ ℂ _ _ x,G.bij_all (z.bij_scale ℂ _ ?_)⟩,rfl⟩
  rw [← extendH_pullH]
  exact (map_ne_zero_iff _ (extendH_injective ..)).mpr hx

include z B in
lemma Station.finite : Module.Finite ℚ (G.Van ℚ a) :=
  Module.Finite.equiv (pairB _ _ _ _ ≪≫ₗ
    (LinearEquiv.ofBijective _ (z.view_bijective B ℚ)).symm)

lemma bc_env (G : Orchard F) : IsBaseChange ℂ (G.castEnv ℚ ℂ) :=
  isBaseChange_extendH_pt ℚ ℂ _ _ _

include z B in
lemma Station.bc_van : IsBaseChange ℂ (G.castVan ℚ ℂ a) := by
  have h : IsBaseChange ℂ (relExtendH ℚ ℂ ((z.arrow B).an (Sp.pt ζ)) F.d) :=
    (IsBaseChange.iff_of_equiv_comm (pairB ..) (pairB ..)
      (LinearMap.ext fun x => (pairB_castB _ _ _ _ x).symm)).mp (Cell.isBaseChange_castB ..)
  exact (IsBaseChange.iff_of_equiv_comm
    (LinearEquiv.ofBijective _ (z.view_bijective B ℚ))
    (LinearEquiv.ofBijective _ (z.view_bijective B ℂ))
    (LinearMap.ext fun x => (z.view_castVan B ℚ ℂ x).symm)).mpr h

/-! ### Gauges -/

open MumfordTate.M.TameFamily (mimic mimic_spec mimic_bijective)

variable (g : Gauge ζ)

namespace Host

def envAct : Module.End ℂ (G.Env ℂ) :=
  mimic (B.abs_bijective ℂ F.d) (g.ordinary _ _)

lemma abs_envAct (x) :
    B.abs ℂ F.d (B.envAct g x) = g.ordinary _ _ (B.abs ℂ F.d x) :=
  mimic_spec ..

lemma envAct_host (g : Gauge ζ) (x) :
    G.host.envAct g x = g.ordinary G.S F.d x := by
  have h := G.host.abs_envAct g x
  rw [abs_host] at h
  exact h

end Host

namespace Station

def vanAct : Module.End ℂ (G.Van ℂ a) :=
  mimic (z.view_bijective B ℂ) (g.relative _ _)

lemma view_vanAct (e) :
    z.view B ℂ (z.vanAct B g e) = g.relative _ _ (z.view B ℂ e) :=
  mimic_spec ..

lemma vanAct_bijective : Bijective (z.vanAct B g) :=
  mimic_bijective _ (g.bijective_relative ..)

def inpAct : Module.End ℂ (G.Inp ℂ a) :=
  mimic (z.edge_bijective ℂ) (g.relative _ _)

lemma edge_inpAct (c) :
    z.edge ℂ (z.inpAct g c) = g.relative _ _ (z.edge ℂ c) :=
  mimic_spec ..

lemma save_act (e) :
    G.save ℂ a (z.vanAct B g e) = B.envAct g (G.save ℂ a e) := by
  apply (B.abs_bijective ℂ F.d).1
  rw [B.abs_envAct,z.abs_save,z.abs_save,z.view_vanAct,g.ordinary_π]

lemma send_act (c) :
    G.send ℂ a (z.inpAct g c) = z.vanAct B g (G.send ℂ a c) := by
  apply (z.view_bijective B ℂ).1
  rw [view_vanAct,view_send,view_send,edge_inpAct,g.relative_δ,g.ordinary_π]

variable (d : G.Dial ℂ)

lemma access_act (e) :
    z.access d (z.vanAct B g e) = g.ordinary _ _ (z.access d e) := by
  apply ((B.piece_gap ℂ d).δ_bijective ((z.arrowPiece B F.W).an (Sp.pt ζ))).1
  rw [← g.relative_δ,δ_access,δ_access,view_vanAct,g.relative_pull (z.arrowPiece_inc B F.W)]

lemma pair_act [AnRegular] [Poincare] [KunB] (c e) :
    d.pair a (z.inpAct g c) (z.vanAct B g e) = g.chi ^ F.r * d.pair a c e := by
  have := z.connected
  have := z.proper
  have := z.smooth
  have p := z.pdPair.toTruePair.supportPair (Sp.pt ζ)
  rw [Dial.pair_def,Dial.pair_def,← smul_eq_mul,← map_smul]
  apply congrArg (d.log a)
  apply (z.abs_bijective ℂ F.top).1
  rw [map_smul,← BaseGauge.ordinary_top g.chi_ne_zero z.dim,
    z.abs_pairTop p z.regular,z.abs_pairTop p z.regular,
    g.ordinary_π,BaseGauge.relative_supportCup g.chi_ne_zero z.pdPair,
    edge_inpAct,access_act]

end Station

end Orchard
end

section
open CategoryTheory AlgebraicGeometry

section

namespace Orchard

open Betti Cell Curves Function

variable {F : Farm ζ} {G : Orchard F} {a : G.good}

/-! ### Endpoint reader -/

namespace Station

variable {K : Cube (Fin F.n) ⥤ SchFT k₀}
    (z : Station K a) (B : G.Host)
    (R : Type) [Field R]

lemma act_pack [HBFinite] (g : Gauge ζ) (x) :
    g.actB _ _ (z.frame.panel.pack ℂ F.r (Sp.pt ζ) x) =
      z.frame.panel.pack ℂ F.r (Sp.pt ζ) (g.relative _ _ x) := by
  obtain ⟨x,rfl⟩ := (pairB (Sp.pt ζ) ℂ F.r z.j).surjective x
  rw [g.relative_pairB,z.frame.panel.pack_pairB,z.frame.panel.pack_pairB,g.actB_pull]

variable [Cube.BettiPair]

def encode : G.Inp R a ≃ₗ[R] (Cube.cell K).HB (Sp.pt ζ) R F.r :=
  LinearEquiv.ofBijective _ (z.frame.code_bijective R F.r z.eqn)

lemma encode_def (c) :
    z.encode R c = z.frame.panel.pack R F.r (Sp.pt ζ) (z.edge R c) := rfl

lemma act_encode [HBFinite] (g : Gauge ζ) (c) :
    g.actB _ _ (z.encode ℂ c) = z.encode ℂ (z.inpAct g c) := by
  rw [encode_def,encode_def,act_pack,edge_inpAct]

lemma cast_encode (c) :
    (Cube.cell K).castB (Sp.pt ζ) F.r ℚ ℂ (z.encode ℚ c) =
      z.encode ℂ (G.castInp ℚ ℂ a c) := by
  rw [encode_def,encode_def,edge_castInp]
  exact z.frame.panel.postS_packS ..

variable {R}

def reader (d : G.Dial R) :
    Reader R ((Cube.cell K).HB (Sp.pt ζ) R F.r) (G.Van R a) (G.Env R) where
  R := d.pair a ∘ₗ (z.encode R).symm
  W := G.send R a ∘ₗ (z.encode R).symm
  q := G.save R a

lemma R_encode (d : G.Dial R) (c e) :
    (z.reader d).R (z.encode R c) e = d.pair a c e := by simp [reader]

lemma W_encode (d : G.Dial R) (c) :
    (z.reader d).W (z.encode R c) = G.send R a c :=
  congrArg (G.send R a) ((z.encode R).symm_apply_apply c)

variable [AnRegular] [Poincare]

include B in
lemma reader_exact (hr : RichRestriction) (d : G.Dial ℚ) : (z.reader d).Exact where
  q_W _ := (exact_δH_πH ℚ _ F.up _).mpr ⟨_,rfl⟩
  ker_W _ := d.detect z.regular (z.rich B hr) (z.nonsingular ℚ) _

include B in
lemma W_ne_zero (hr : RichRestriction) (d : G.Dial ℚ)
    (c : (Cube.cell K).HB (Sp.pt ζ) ℤ F.r) (h : Bright c) :
    (z.reader d).W ((Cube.cell K).castB (Sp.pt ζ) F.r ℤ ℚ c) ≠ 0 := by
  obtain ⟨u,eu⟩ := (z.encode ℚ).surjective ((Cube.cell K).castB (Sp.pt ζ) F.r ℤ ℚ c)
  rw [← eu,W_encode,Ne,d.send_zero z.regular (z.rich B hr)]
  intro hu
  apply (bright_iff c).mp h
  apply (singleB (Sp.pt ζ) ℚ F.r z.Y).injective
  have h := z.frame.origin_code z.eqn ℚ F.r u
  change singleB _ _ _ _ (pullB _ _ _ _ (z.encode ℚ u)) =
    z.abs ℚ F.r (G.rootMap ℚ a u) at h
  rw [eu,hu,map_zero] at h
  rw [map_zero]
  exact h

variable [HBFinite]

include B in
lemma reader_bc {d : G.Dial ℚ} {f : G.Dial ℂ} (h : d.Up f) :
    (z.reader d).BC (z.reader f) ((Cube.cell K).castB (Sp.pt ζ) F.r ℚ ℂ)
      (G.castVan ℚ ℂ a) (G.castEnv ℚ ℂ) where
  bci := isBaseChange_castB ..
  bcj := z.bc_van B
  bck := G.bc_env
  quot _ := G.save_cast ..
  pair c _ := by
    obtain ⟨u,rfl⟩ := (z.encode ℚ).surjective c
    rw [cast_encode,R_encode,R_encode,h.pair z.regular]
  write c := by
    obtain ⟨u,rfl⟩ := (z.encode ℚ).surjective c
    rw [cast_encode,W_encode,W_encode,send_cast]

lemma reader_symmetry [KunB] (d : G.Dial ℂ) (g : Gauge ζ) :
    (z.reader d).Symmetry (g.chi ^ F.r) (g.actB _ _) (z.vanAct B g) (B.envAct g) where
  nz := pow_ne_zero _ g.chi_ne_zero
  surj := (z.vanAct_bijective B g).2
  pair c _ := by
    obtain ⟨u,rfl⟩ := (z.encode ℂ).surjective c
    rw [act_encode,R_encode,R_encode,pair_act]
  write c := by
    obtain ⟨u,rfl⟩ := (z.encode ℂ).surjective c
    rw [act_encode,W_encode,W_encode,send_act]
  quot := z.save_act B g

end Station

end Orchard

end
end

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
