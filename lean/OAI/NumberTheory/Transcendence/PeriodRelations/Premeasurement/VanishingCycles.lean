module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.SlicePullback
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFrame
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCoeff
import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacTransport
import Mathlib.Analysis.Convex.Contractible

/-!
# The vanishing packet

Port of `One/M/Mono` TamePL, Frame, Pairing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open MumfordTate.M hiding Farm

variable {k₀ : Type} [Field k₀] {ζ : k₀ →+* ℂ}

section
open CategoryTheory AlgebraicGeometry

namespace Orchard

open Set Function Topology Betti

variable {F : Farm ζ} (G : Orchard F) {U : F.X.X.Opens}

abbrev total := G.S.pt (Sp.pt ζ)
abbrev part (U : F.X.X.Opens) := (G.overOpen U).pt (Sp.pt ζ)
abbrev locus (U : F.X.X.Opens) : Set G.total :=
  copen (G.p.hom ⁻¹ᵁ U)

/-- The vanishing packet marked over the auxiliary open. -/
def packet : VanPacket G.total G.P where
  f := G.f
  good := G.good
  marked := G.locus F.W
  proper := G.proper
  sep := by infer_instance
  sep_base := by infer_instance
  move := G.move_good

abbrev Y (a : G.good) : Set G.total := G.packet.Y a

abbrev locIn (U : F.X.X.Opens) : C(G.part U,G.total) := (G.inc U).an (Sp.pt ζ)
abbrev locOut (U : F.X.X.Opens) : C(G.part U,(F.X.openSub U).pt (Sp.pt ζ)) :=
  (G.pOpen U).an (Sp.pt ζ)

lemma embedding_locIn (U : F.X.X.Opens) : IsOpenEmbedding (G.locIn U) :=
  (G.inc U).isOpenEmbedding_an (Sp.pt ζ)

lemma open_locus (U : F.X.X.Opens) : IsOpen (G.locus U) :=
  (G.embedding_locIn U).isOpen_range

lemma mem_locus (U : F.X.X.Opens) (x : G.total) :
    x ∈ G.locus U ↔ G.p.hom x.1.support ∈ U := by
  change x ∈ range ((G.inc U).an (Sp.pt ζ)) ↔ _
  rw [SFT.Hom.range_an,SFT.mem_anSet,inc,SFT.openImm_hom,Scheme.Opens.range_ι]
  rfl

variable (R : Type) [Ring R]

lemma locOut_bijective (h : U ≤ F.U) (n : ℤ) :
    Bijective (pullH R (G.locOut U) n) :=
  pullH_bijective_triv R _ ((G.trivial' h).homeomorph _) (fun _ => rfl) n

abbrev partLocus (U : F.X.X.Opens) : G.part U ≃ₜ G.locus U :=
  (G.embedding_locIn U).isEmbedding.toHomeomorph

private lemma pencil_locus (h : U ≤ F.U) (n : ℤ) :
    Bijective (pullH R (subMap (G.packet.fst G.s) (mapsTo_preimage _ (G.locus U))) n) := by
  let p : C(G.locus U,(F.X.openSub U).pt (Sp.pt ζ)) :=
    ⟨fun x => G.locOut U ((G.partLocus U).symm x), by fun_prop⟩
  let f : C(G.locus U,G.P) := G.f.comp (subVal _)
  have hp : IsHomeomorph (fun x => (p x,(f x).1)) := by
    convert (G.trivial' h).comp (G.partLocus U).symm.isHomeomorph using 1
    exact funext fun x => Prod.ext rfl
      (congrArg (fun z : G.locus U => (f z).1) ((G.partLocus U).apply_symm_apply x).symm)
  let e : (G.packet.fst G.s ⁻¹' G.locus U) ≃ₜ Pencil.PB f G.s := {
    toFun x := ⟨(⟨x.1.1.1,x.2⟩,x.1.1.2),x.1.2⟩
    invFun x := ⟨⟨(x.1.1.1,x.1.2),x.2⟩,x.1.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  apply (Bijective.of_comp_iff _
    (pullH_bijective_triv R p (hp.homeomorph _) (fun _ => rfl) n)).mp
  rw [← LinearMap.coe_comp, ← pullH_comp]
  apply pullH_bijective
  clear_value p
  have hpb := Pencil.homeo_PB (p := p) f.continuous hp G.s
  have hb := hpb.comp e.isHomeomorph
  exact hb

/-! ### PL -/

lemma support_specialize (a : G.P) (n : ℤ) :
    Bijective (Support.res ℚ (G.f ⁻¹' {a}) (G.locus F.U) n) :=
  CanMove.bijective_res ℚ G.f G.proper (.space a) (G.open_locus _) G.move_boundary n

lemma pencil_support (n : ℤ) :
    Bijective (subPull ℚ (G.packet.fst G.s) (mapsTo_preimage _ (G.locus F.U)) n) := by
  let k := G.packet.fst G.s
  let g := G.packet.pr G.s
  have bij := CanMove.bijective_res ℚ g (G.packet.pr_proper G.s) (.space 0)
    ((G.open_locus F.U).preimage k.continuous)
    (fun x hx => (G.move_boundary (k x) hx).pullback_subtype (Pencil.line G.s).continuous) n
  apply (Bijective.of_comp_iff' bij _).mp
  rw [Support.res,← LinearMap.coe_comp,subPull_comp]
  exact Support.bijective_of_range ℚ _ _ _
    ((G.packet.fst_embedding G.s).comp .subtypeVal)
    (G.packet.fst_range_fiber G.s 0) rfl
    (G.support_specialize _ n)

lemma connected_good : PathConnectedSpace G.good :=
  isPathConnected_iff_pathConnectedSpace.mp G.path_good

lemma sharpPencil : G.packet.SharpPencil G.s F.d G.nodes where
  toIsPencil := G.pencil
  total := (Support.bijective_pull_iff ℚ _ _ G.pencil_support).mpr
    (G.pencil_locus ℚ le_rfl)
  joined := G.connected_good

/-! ### Restriction over the goal affine -/

abbrev partY (U : F.X.X.Opens) (a : G.good) : Set (G.part U) :=
  G.locIn U ⁻¹' G.Y a

lemma bijective_restrict (a : G.good) (n : ℤ) :
    Bijective (subPull ℚ (G.locIn F.U) (mapsTo_preimage _ (G.Y a)) n) :=
  Support.bijective_of_range ℚ (G.locus F.U) _ _
    (G.embedding_locIn F.U).isEmbedding rfl rfl
    (Support.flip ℚ (G.support_specialize a.1) n)

/-- Read goal affine cohomology from total cohomology. -/
def ontoAffine (n : ℤ) : cohom R G.total n →ₗ[R] cohom R (F.A.pt (Sp.pt ζ)) n :=
  (LinearEquiv.ofBijective _ (G.locOut_bijective R le_rfl n)).symm.toLinearMap ∘ₗ
    pullH R (G.locIn F.U) n

lemma pull_ontoAffine (n : ℤ) (x) :
    pullH R (G.locOut F.U) n (G.ontoAffine R n x) = pullH R (G.locIn F.U) n x :=
  (LinearEquiv.ofBijective _ (G.locOut_bijective R le_rfl n)).apply_symm_apply _

lemma ontoAffine_surjective (a : G.good) (n : ℤ)
    (h : Subsingleton (cohom ℚ (G.partY F.U a) n)) :
    Surjective (G.ontoAffine ℚ n ∘ₗ πH ℚ (subVal (G.Y a)) n) := by
  intro x
  obtain ⟨y,hy⟩ := (exact_πH_pullH ℚ (subVal (G.partY F.U a)) n
    (pullH ℚ (G.locOut F.U) n x)).mp (h.elim ..)
  obtain ⟨z,rfl⟩ := (G.bijective_restrict a n).2 y
  refine ⟨z, (G.locOut_bijective ℚ le_rfl n).1 ?_⟩
  erw [LinearMap.comp_apply,pull_ontoAffine, ← hy,subPull_def,πH_relPullH]

lemma low (a : G.good) {n : ℤ} (hn : n < F.r) :
    Bijective (pullH ℚ (subVal (G.Y a)) n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ _ n x).mp hx
    rw [(G.sharpPencil.concentrated (n := n) (by unfold Farm.d; omega) a).elim y 0,map_zero]
  · exact fun x => (exact_pullH_δH ℚ _ rfl x).mp
      ((G.sharpPencil.concentrated (n := n+1) (by unfold Farm.d; omega) a).elim ..)

lemma connected (a : G.good) : PathConnectedSpace (G.Y a) :=
  (pathConnectedSpace_iff_bijective _ (G.low a (by have := F.lower; omega))).mpr G.path_S

end Orchard
end

section
open AlgebraicGeometry CategoryTheory
open Set Function Topology

namespace Orchard

open Betti

variable {F : Farm ζ} {S T : Scheme.{0}}

section

variable (G : Orchard F)

/-- Boundary of a good fiber. -/
abbrev outer (a : G.good) : Set (G.Y a) := (G.packet.core a)ᶜ

/-- Model of an algebraic slice including boundary cube data. -/
structure Frame (d : T ⟶ Sp k₀) (K : Cube (Fin F.n) ⥤ SFT T) where
  slice : G.Slice d (K.obj Cube.empty)
  cube : slice.IsCube K
  panel : Cube.Panel K

end

variable {d : T ⟶ Sp k₀} {d' : S ⟶ Sp k₀}
variable {G : Orchard F} {a b : G.good}

namespace Slice

variable {X : SFT T} (A : G.Slice d X) {t : d.An (Sp.pt ζ)}

lemma pointOver (x : X.pt t.val) :
    G.S.π.pt (A.map.pt x.val) = Sp.pt ζ := by
  obtain ⟨e,_⟩ := (A.bij t).mapsTo x.prop
  exact e

def pointAll (t : d.An (Sp.pt ζ)) : C(X.pt t.val,G.total) :=
  ⟨_, (A.map.continuous_pt.comp continuous_subtype_val).subtype_mk (fun x => A.pointOver (t := t) x)⟩

lemma pointAll_mem (h : A.g t = a) (x : X.pt t.val) : A.pointAll t x ∈ G.Y a := by
  obtain ⟨e,v⟩ := (A.bij t).mapsTo x.prop
  exact v.trans (congrArg Subtype.val h)

def point (h : A.g t = a) : C(X.pt t.val,G.Y a) :=
  ⟨_, (A.pointAll t).continuous.subtype_mk (A.pointAll_mem h)⟩

lemma mem_locus (h : A.g t = a) (U : F.X.X.Opens) (x : X.pt t.val) :
    (A.point h x).val ∈ G.locus U ↔ A.p x.val.support ∈ U :=
  G.mem_locus U _

open Limits

lemma homeo (h : A.g t = a) : IsHomeomorph (A.point h) := by
  have : IsClosedImmersion (prod.lift X.π A.p) := A.closed
  let k (y : G.Y a) := (t.val,G.p.hom.pt y.1.1)
  have ck : Continuous k :=
    continuous_const.prodMk (G.p.hom.continuous_pt.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have e : k ∘ A.point h = Scheme.pt.prodHomeomorph T F.X.X ∘
      (prod.lift X.π A.p).pt ∘ Subtype.val := by
    funext x
    change (t.val,G.p.hom.pt (A.map.pt x.1)) =
      (Scheme.Hom.pt prod.fst _, Scheme.Hom.pt prod.snd _)
    rw [comp_apply, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp,
      prod.lift_fst, prod.lift_snd]
    exact Prod.ext x.2.symm rfl
  have i : IsEmbedding (A.point h) := IsEmbedding.of_comp (A.point h).continuous ck (by
    rw [e]
    exact (Homeomorph.isEmbedding _).comp
      ((prod.lift X.π A.p).isEmbedding_pt.comp .subtypeVal))
  rw [isHomeomorph_iff_isEmbedding_surjective]
  subst a
  exact ⟨i,fun y => by
    obtain ⟨x,hx,e⟩ := (A.bij t).surjOn ⟨y.val.prop,y.prop⟩
    exact ⟨⟨x,hx⟩,Subtype.ext (Subtype.ext e)⟩⟩

end Slice

/-! ### Frame coding -/

variable {J : Cube (Fin F.n) ⥤ SFT S} {K : Cube (Fin F.n) ⥤ SFT T} {u : S ⟶ T}

namespace Frame

variable (M : Frame G d K)

abbrev g := M.slice.g
abbrev main (_ : Frame G d K) := K.obj Cube.empty
abbrev j : M.panel.D ⟶ M.main := M.panel.j

lemma range_j (x : M.main.X) :
    x ∈ range M.j.hom ↔ M.slice.p x ∉ F.W := by
  rw [j, M.panel.range_eq, mem_iUnion, F.memW]
  push Not
  exact exists_congr fun i => by
    rw [M.cube.range,Slice.D,Scheme.IdealSheafData.support_comap]
    rfl

variable {t : d.An (Sp.pt ζ)} (h : M.g t = a)

abbrev point : C(M.main.pt t.val,G.Y a) := M.slice.point h

lemma range_bd :
    M.point h ⁻¹' G.outer a = range (M.j.an t.val) := by
  ext x
  rw [M.j.range_an,SFT.mem_anSet,M.range_j]
  exact not_congr (M.slice.mem_locus h F.W x)

lemma maps_bd : MapsTo (M.point h) (range (M.j.an t.val)) (G.outer a) :=
  (M.range_bd h).ge

abbrev bd : C(M.panel.D.pt t.val,G.outer a) := MumfordTate.M.TameFamily.Edge.bd _ _ (M.maps_bd h)

lemma bd_homeo : IsHomeomorph (M.bd h) :=
  MumfordTate.M.TameFamily.Edge.bd_homeo _ _ (M.maps_bd h) (M.j.isEmbedding_an t.val) (M.slice.homeo h) (M.range_bd h)

variable (R : Type) [Ring R] (i : ℤ)

/-- Encode a fiber support class in the cube. -/
def code : subH R (G.outer a) i →ₗ[R] (Cube.cell K).HB t.val R i :=
  M.panel.pack R i t.val ∘ₗ MumfordTate.M.TameFamily.Edge.pull R i _ _ (M.maps_bd h)

lemma code_bijective [Cube.BettiPair] {k : Type} [Field k]
    {L : Cube (Fin F.n) ⥤ SchFT k} {l : Sp k ⟶ Sp k₀} (N : Frame G l L)
    {t : l.An (Sp.pt ζ)} (h : N.g t = a) :
    Bijective (N.code h R i) := by
  rw [code,LinearMap.coe_comp]
  exact (N.panel.pack_bijective R i t.val N.cube.cartesian
    (fun _ => N.cube.closed _)).comp
    (MumfordTate.M.TameFamily.Edge.pull_bijective _ _ _ _ _ (N.j.isEmbedding_an t.val) (N.slice.homeo h) (N.range_bd h))

lemma origin_code (x) :
    Cell.singleB t.val R i _ (Cell.pullB t.val R i (Cube.fromOrigin K) (M.code h R i x)) =
      pullH R (M.point h) i (πH R _ i x) := by
  erw [code,LinearMap.comp_apply,M.panel.origin_pack,MumfordTate.M.TameFamily.Edge.pull,πH_relPullH]

def bc (c : SFT.CartNat u J K) (ov : u ≫ d = d') : Frame G d' J where
  slice := M.slice.baseChange (c.app Cube.empty) ov
  cube := M.cube.baseChange c ov
  panel := M.panel.bc c

lemma g_bc {c : SFT.CartNat u J K} (ov : u ≫ d = d') {s : d'.An (Sp.pt ζ)}
    (h' : u.pt s.val = t.val) : (M.bc c ov).g s = M.g t :=
  congrArg M.g (show u.an ov s = t from Subtype.ext h')

lemma pullB_code (c : SFT.CartNat u J K) (ov : u ≫ d = d') {s : d'.An (Sp.pt ζ)} (h' : u.pt s.val = t.val) (x) :
    (Cube.along c).pullB R i h' (M.code h R i x) =
      (M.bc c ov).code ((M.g_bc ov h').trans h) R i x := by
  rw [code,LinearMap.comp_apply,M.panel.pullB_pack]
  refine congrArg ((M.panel.bc c).pack R i s.val) (MumfordTate.M.TameFamily.Edge.rel_pull R _ _ _ _ _ _ _ _
    ((M.bc c ov).maps_bd ((M.g_bc ov h').trans h)) ?_ x)
  exact ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (Scheme.pt.pt_comp ..).symm)

end Frame

lemma route_outer (p : Path a b) :
    MapsTo (G.packet.route p) (G.outer b) (G.outer a) :=
  fun _ => (not_congr (G.packet.route_mem p _)).mpr

namespace Frame

open scoped unitInterval

def forget (e : C(I,d.An (Sp.pt ζ))) : C(I,T.pt ℂ) :=
  ⟨fun z => (e z).val, continuous_subtype_val.comp e.continuous⟩

variable (M : Frame G d K) (R : Type) [Ring R] (i : ℤ)

/-- The two endpoint codes across a path are obtained from a single
cube class on the probe. -/
lemma horizontal (e : C(I,d.An (Sp.pt ζ))) (p : Path a b) (eq : ∀ z, M.g (e z) = p z)
    {t t' : d.An (Sp.pt ζ)} (h : M.g t = a) (h' : M.g t' = b)
    (l : forget e 0 = t.val) (r : forget e 1 = t'.val)
    (x : subH R (G.outer a) i) :
    ∃ y,
      (Cube.cell K).evB R i (forget e) 0 l y = M.code h R i x ∧
      (Cube.cell K).evB R i (forget e) 1 r y =
        M.code h' R i (subPull R _ (route_outer p) i x) := by
  let D := SFT.anProbe (forget e)
  let q : C(D.obj M.main,G.packet.probe p.toContinuousMap) :=
    ⟨fun z => ⟨((M.point (eq z.1.2) ⟨_,z.2⟩).1,z.1.2),
      (M.point (eq z.1.2) ⟨_,z.2⟩).2⟩, by
      have hz : Continuous (fun z : D.obj M.main => (z.val : M.main.X.pt ℂ × I)) :=
        continuous_subtype_val
      exact (((M.slice.map.continuous_pt.comp hz.fst).subtype_mk _).prodMk
        hz.snd).subtype_mk _⟩
  let f := (G.packet.back p).map.comp q
  have mf : MapsTo f (range (D.map M.j).hom) (G.outer a) := by
    rintro _ ⟨z,rfl⟩
    exact (not_congr ((G.packet.back p).mem_map (q ((D.map M.j).hom z)))).mpr
      (M.maps_bd (eq z.1.2) (mem_range_self (⟨_,z.2⟩ : M.panel.D.pt (e z.1.2).val)))
  refine ⟨M.panel.packS R i (SFT.anProbe (forget e)) (MumfordTate.M.TameFamily.Edge.pull R i _ _ mf x), ?_, ?_⟩
  · rw [M.panel.evB_packS, code,LinearMap.comp_apply]
    refine congrArg (M.panel.pack R i t.val) (MumfordTate.M.TameFamily.Edge.rel_pull R _ _ _ _ _ _ mf _ (M.maps_bd h) ?_ x)
    exact ContinuousMap.ext fun z => (G.packet.back p).left (M.point h z)
  · have m : MapsTo ((G.packet.route p).comp (M.point h'))
        (range (M.j.an t'.val)) (G.outer a) :=
      (route_outer p).comp (M.maps_bd h')
    rw [M.panel.evB_packS, code,LinearMap.comp_apply]
    exact congrArg (M.panel.pack R i t'.val)
      ((MumfordTate.M.TameFamily.Edge.rel_pull R _ _ _ _ _ _ mf _ m rfl x).trans
       (MumfordTate.M.TameFamily.Edge.pull_sub R _ _ _ _ _ _ m rfl x).symm)

end Frame

end Orchard
end

section
section

open Betti Set Function Topology

abbrev Farm.top (F : Farm ζ) : ℤ := 2*F.r

lemma Farm.up (F : Farm ζ) : (F.r:ℤ) + 1 = F.d := by simp [Farm.d]

lemma Farm.middle (F : Farm ζ) : (F.r:ℤ) + F.r = F.top := (two_mul _).symm

namespace Orchard

variable {F : Farm ζ} (G : Orchard F) (R : Type) [Field R]

abbrev center (a : G.good) := G.packet.core a

abbrev Van (a : G.good) := G.packet.E R F.d a

abbrev Inp (a : G.good) := subH R (G.outer a) F.r

abbrev Env := cohom R G.total F.d

abbrev Regular (a : G.good) :=
  SupportPair (subVal (G.outer a)) (subVal (G.center a))

lemma regular {a : G.good} (h : BettiRegular (G.Y a)) (h' : BettiRegular (G.outer a)) :
    G.Regular a :=
  SupportPair.val h h'
    ((G.open_locus F.W).preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    (fun x hx => ⟨⟨x,not_not.mp hx⟩,rfl⟩)

abbrev rootMap (a : G.good) : G.Inp R a →ₗ[R] cohom R (G.Y a) F.r :=
  πH R _ _

abbrev δ (a : G.good) : cohom R (G.Y a) F.r →ₗ[R] G.Van R a :=
  δH R _ F.up

/-- Restrict and scale. -/
def scale (θ : cohom R G.total F.top) (a : G.good) :
    R →ₗ[R] cohom R (G.Y a) F.top :=
  LinearMap.toSpanSingleton R _ (pullH R (subVal _) _ θ)

structure Dial where
  gap : HGap R F.r F.d G.packet.marked
  θ : cohom R G.total F.top
  bij (a) : Bijective (G.scale R θ a)

section
variable {R} {a b : G.good}

lemma route_scale (p : Path a b) (θ : cohom R G.total F.top) (r) :
    pullH R (G.packet.route p) _ (G.scale R θ a r) = G.scale R θ b r := by
  erw [scale,LinearMap.toSpanSingleton_apply,map_smul,G.packet.pullH_route_total]
  rfl

lemma bij_all {θ : cohom R G.total F.top} (h : Bijective (G.scale R θ a))
    (b : G.good) : Bijective (G.scale R θ b) := by
  have := G.connected_good
  let p : Path a b := PathConnectedSpace.somePath a b
  exact (funext (G.route_scale p θ)) ▸
    (G.packet.bijective_pullH_route R F.top p).comp h

namespace Dial

variable {G} (d : G.Dial R)

abbrev scale (a : G.good) := G.scale R d.θ a

def log (a : G.good) : cohom R (G.Y a) F.top ≃ₗ[R] R :=
  (LinearEquiv.ofBijective _ (d.bij a)).symm

lemma scale_log (x) : d.scale a (d.log a x) = x :=
  (d.log a).symm_apply_apply x

lemma log_route (p : Path a b) (x) :
    d.log b (pullH R (G.packet.route p) _ x) = d.log a x := by
  apply (d.bij b).1
  rw [scale_log, ← G.route_scale p, scale_log]

abbrev enter (a : G.good) : G.Van R a →ₗ[R] cohom R (G.center a) F.r :=
  d.gap.arrival _

def pairTop (a : G.good) :
    G.Inp R a →ₗ[R] G.Van R a →ₗ[R] cohom R (G.Y a) F.top :=
  (((supportCup _ (subVal (G.center a)) F.middle).compr₂ (πH R _ _)).comp (d.enter a)).flip

lemma pairTop_apply (c e) :
    d.pairTop a c e =
      πH R _ _ (supportCup _ (subVal (G.center a)) F.middle (d.enter a e) c) := rfl

def pair (a : G.good) : G.Inp R a →ₗ[R] G.Van R a →ₗ[R] R :=
  (d.pairTop a).compr₂ (d.log a).toLinearMap

lemma pair_def (c e) :
    d.pair a c e = d.log a (d.pairTop a c e) := rfl

variable [SupportProducts]

lemma pair_δ (ha : G.Regular a) (c y) :
    d.pair a c (G.δ R a y) = d.log a (cupH F.middle y (G.rootMap R a c)) := by
  rw [pair_def,pairTop_apply,δ,enter,d.gap.arrival_δ,ha.supportCup_pullH,πH_relCupRightH]

lemma pair_route (ha : G.Regular a) (hb : G.Regular b) (p : Path a b) (c e) :
    d.pair b (subPull R _ (route_outer p) _ c) (G.packet.tr R F.d (.mk p) e) =
      d.pair a c e := by
  erw [pair_def,pair_def,← d.log_route p,pairTop_apply,pairTop_apply,
    enter,G.packet.arrival_tr, subPull_def,
    ← hb.relPullH_supportCup F.middle ha _ _ _ _ rfl, πH_relPullH]
  rfl

end Dial

variable (R)

/-- Writer. -/
abbrev send (a : G.good) : G.Inp R a →ₗ[R] G.Van R a :=
  G.δ R a ∘ₗ G.rootMap R a

lemma send_route (p : Path a b) (c) :
    G.send R b (subPull R _ (route_outer p) _ c) =
      G.packet.tr R F.d (.mk p) (G.send R a c) := by
  simp only [send, LinearMap.comp_apply, δ, rootMap, subPull_def]
  erw [G.packet.tr_δ, πH_relPullH]

abbrev save (a : G.good) : G.Van R a →ₗ[R] G.Env R :=
  πH R _ _

end

/-! ### Coefficients -/

variable (L : Type) [Field L] [Algebra R L] (a : G.good)

abbrev castVan : G.Van R a →ₗ[R] G.Van L a := relExtendH R L _ _
abbrev castInp : G.Inp R a →ₗ[R] G.Inp L a := relExtendH R L _ _
abbrev castEnv : G.Env R →ₗ[R] G.Env L := extendH R L _ _

lemma save_cast (e) :
    G.save L a (G.castVan R L a e) = G.castEnv R L (G.save R a e) :=
  (postH_πH ..).symm

lemma send_cast (c) :
    G.send L a (G.castInp R L a c) = G.castVan R L a (G.send R a c) := by
  simp only [send,LinearMap.comp_apply,δ,rootMap,castInp,castVan,relExtendH_eq,
    relPostH_δH,postH_πH]

lemma scale_cast (θ) (r) :
    G.scale L (extendH R L _ _ θ) a (algebraMap R L r) =
      extendH R L _ _ (G.scale R θ a r) := by
  simp only [scale,LinearMap.toSpanSingleton_apply,map_smul,extendH_pullH,algebraMap_smul]

namespace Dial

variable {G R L a} (d : G.Dial R) (f : G.Dial L)

def Up : Prop :=
  f.θ = extendH R L _ _ d.θ

lemma enter_cast (e) :
    f.enter a (G.castVan R L a e) = extendH R L _ _ (d.enter a e) := by
  apply (f.gap.δ_bijective (HGap.atPiece (G.Y a) _)).1
  erw [enter,f.gap.δ_arrival,extendH_eq,← relPostH_δH,enter,d.gap.δ_arrival,
    HGap.res,HGap.res,relPostH_relPullH]
  rfl

variable {d f}

lemma Up.log (h : d.Up f) (x) :
    f.log a (extendH R L _ _ x) = algebraMap R L (d.log a x) := by
  apply (f.bij a).1
  rw [scale_log,h,scale_cast,scale_log]

lemma Up.pair [SupportProducts] (h : d.Up f) (ha : G.Regular a) (c e) :
    f.pair a (G.castInp R L a c) (G.castVan R L a e) =
      algebraMap R L (d.pair a c e) := by
  rw [pair_def,pair_def,← h.log,pairTop_apply,pairTop_apply,enter_cast d,
    extendH_eq,extendH_eq,postH_πH,ha.relPostH_supportCup]
  rfl

end Dial

/-! ### Middle pairing -/

/-- Ambient nondegeneracy. -/
def Rich : Prop :=
  ∀ y, G.δ R a y = 0 →
    (∀ x, G.δ R a x = 0 → cupH F.middle x y = 0) → y = 0

def Nonsingular : Prop :=
  ∀ y : cohom R (G.Y a) F.r, (∀ x, cupH F.middle x y = 0) → y = 0

namespace Dial

variable [SupportProducts] {G R a} (d : G.Dial R) (ha : G.Regular a)
include d ha

lemma send_zero (rich : G.Rich R a) (c) :
    G.send R a c = 0 ↔ G.rootMap R a c = 0 := by
  constructor
  · intro h
    apply rich _ h
    intro x hx
    apply (d.log a).injective
    rw [← d.pair_δ ha,hx,map_zero,map_zero]
  · intro h
    rw [send,LinearMap.comp_apply,h,map_zero]

lemma detect (rich : G.Rich R a) (nons : G.Nonsingular R a) (c) :
    G.send R a c = 0 ↔ ∀ e, G.save R a e = 0 → d.pair a c e = 0 := by
  rw [d.send_zero ha rich]
  constructor
  · intro h e he
    obtain ⟨x,rfl⟩ := (exact_δH_πH R _ F.up e).mp he
    rw [d.pair_δ ha,h,map_zero,map_zero]
  · intro h
    apply nons
    intro x
    apply (d.log a).injective
    rw [← d.pair_δ ha,h,map_zero]
    exact (exact_δH_πH R _ F.up _).mpr ⟨x,rfl⟩

end Dial

end Orchard
end
end

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
