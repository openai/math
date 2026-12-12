module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.NeronSeveri
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
import Mathlib.GroupTheory.FiniteAbelian.Basic
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kodaira
public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Thresholds
public import OAI.NumberTheory.Transcendence.Geo.Proj.Normalization
public import OAI.NumberTheory.Transcendence.Geo.Proj.Segre
public import OAI.NumberTheory.Transcendence.Geo.QC.Comparison
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Lefschetz
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

@[expose] public section
noncomputable section

/-!
# Kernel of c₁

For any separated finite type scheme over an algebraically closed
subfield k of ℂ, the first Chern class has kernel the maximal divisible
subgroup. Combine finite generation of Betti and our Kummer division
lemma.

For a smooth projective such X, this subgroup coincides with the
subgroup of line bundles algebraically equivalent to zero. Clearly a
family provides equality of c₁ by homotopy. For the converse inclusion,
we reduce to a boundedness property: the kernel's members are covered
by a finite type family. For then kernel / algebraic equivalence is
finite; also divisible.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open CategoryTheory AlgebraicGeometry Betti
open AGp.Duality (star pull pull_pull)

variable {k : Type} [Field k] (X : SchFT k) (s : (Sp k).pt ℂ)

class BoundedKernel : Prop where
  cover {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k)
    [Smooth X.π] [IsProjective X.π] (s : (Sp k).pt ℂ) :
    ∃ (T : SchFT k) (F : Pic (X.prod T)), ∀ L, X.c1 s L = 0 →
      ∃ t : star k ⟶ T, pull (slice X t) F = cl X L

theorem noDiv {G : Type} [AddCommGroup G] [AddGroup.FG G]
    (x : G) (h : ∀ n : ℕ, n ≠ 0 → ∃ y, n • y = x) : x = 0 := by
  obtain ⟨d,ι,_,p,hp,k,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  apply e.injective
  rw [map_zero]
  refine Prod.ext (Finsupp.ext (fun i => ?_)) ?_
  · let n := ((e x).1 i).natAbs + 1
    have hd : (n:ℤ) ∣ (e x).1 i := by
      obtain ⟨y,hy⟩ := h n (Nat.succ_ne_zero _)
      use (e y).1 i
      rw [← hy,map_nsmul]
      exact nsmul_eq_mul ..
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  · ext i
    obtain ⟨y,rfl⟩ := h (p i ^ k i) (pow_ne_zero _ (hp i).ne_zero)
    rw [map_nsmul]
    change (p i ^ k i) • (e y).2 i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

variable [ChernLaws]

def picClass : Pic X →+ cohom ℤ (X.pt s) 2 :=
  let f : X.X.Line →* Multiplicative (cohom ℤ (X.pt s) 2) := {
    toFun L := Multiplicative.ofAdd (X.c1 s L)
    map_one' := congrArg _ (X.c1_one s)
    map_mul' L M := congrArg _ (X.c1_mul s L M) }
  (QuotientGroup.lift _ f (fun L h => by
    change X.c1 s L = 0
    rw [← X.c1_one]
    apply X.c1_eq
    apply (cl_eq X).mp
    exact (QuotientGroup.eq_one_iff _).mpr h)).toAdditive

theorem picClass_cl (L) : picClass X s (cl X L) = X.c1 s L := rfl

theorem maxDiv_le [Cell.HBFinite] : maxDiv (Pic X) ≤ (picClass X s).ker := by
  have := finite_pt ℤ X s 2
  have := Module.Finite.iff_addGroup_fg.mp this
  intro x hx
  apply noDiv (picClass X s x)
  intro n hn
  obtain ⟨y,_,rfl⟩ := maxDiv_isDivisible n hn x hx
  exact ⟨picClass X s y, (map_nsmul ..).symm⟩

variable [IsAlgClosed k] [AnRegular]

theorem ker_divisible [EtaleAnFacts] [ZigComparison] [ArtinComparison] :
    IsDivisible (picClass X s).ker := by
  intro n hn x hx
  obtain ⟨L,rfl⟩ := cl_surjective X x
  have : NeZero n := ⟨hn⟩
  obtain ⟨M,e,h⟩ := c1_division X s n L 0 (by rw [smul_zero]; exact hx)
  exact ⟨cl X M,h,(cl_eq X).mpr e⟩

omit [ChernLaws] in
theorem pathConn [Analytic.Connectivity] [ConnectedSpace X.X] : PathConnectedSpace (X.pt s) := by
  have := (Analytic.Connectivity.conn_iff X s).mpr (inferInstance : ConnectedSpace X.X)
  have := (AnRegular.regular X s).slc
  exact .of_locallyPathConnectedSpace

variable {T : SchFT k}
section
omit [ChernLaws]

def slicePt (t : T.pt s) : C(X.pt s, (X.prod T).pt s) :=
  ⟨fun x => (X.prodPtHomeo T s).symm (x,t),
    (X.prodPtHomeo T s).symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

omit [IsAlgClosed k] [AnRegular] in
theorem slicePt_star (t : star k ⟶ T) :
    slicePt X s (t.pt (SFT.basePt s)) = (slice X t).an s := by
  refine DFunLike.ext _ _ fun x => ?_
  change SFT.pairPt .. = (slice X t).pt x
  simp [slice, SFT.basePt_unique (X.toBase.pt x)]

theorem slicePt_homotopic [Analytic.Connectivity] [ConnectedSpace T.X]
    (a b : T.pt s) : (slicePt X s a).Homotopic (slicePt X s b) := by
  have := pathConn T s
  let p := PathConnectedSpace.somePath a b
  refine ⟨{
    toFun := fun z => (X.prodPtHomeo T s).symm (z.2,p z.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp [slicePt]
    map_one_left := fun x => by simp [slicePt] }⟩

end

theorem algTrivial_le [Analytic.Connectivity] :
    algTrivial X ≤ (picClass X s).ker := by
  rw [algTrivial, AddSubgroup.closure_le]
  rintro _ ⟨T,hT,F,t,u,rfl⟩
  obtain ⟨L,rfl⟩ := cl_surjective _ F
  change picClass X s (cl X _ - cl X _) = 0
  rw [map_sub, sub_eq_zero, picClass_cl, picClass_cl, X.c1_pull, X.c1_pull,
    ← slicePt_star, ← slicePt_star]
  rw [pullH_eq_of_homotopic ℤ (slicePt_homotopic X s _ (u.pt (SFT.basePt s)))]

section
omit [ChernLaws] [IsAlgClosed k] [AnRegular]

-- Lean proof from Two/Nori/Component (to avoid a large import)
open ConnectedComponents TopologicalSpace in
theorem finite_cc (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (ConnectedComponents X) := by
  obtain ⟨g,hg⟩ := (surjective_coe (α := X)).hasRightInverse
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  refine Finite.of_injective
    (fun i => (⟨_,irreducibleComponent_mem_irreducibleComponents (g i)⟩ : irreducibleComponents X))
    (fun i j h => ?_)
  have he : irreducibleComponent (g i) = irreducibleComponent (g j) := congrArg Subtype.val h
  rw [← hg i, ← hg j, coe_eq_coe']
  have hi : IsIrreducible (irreducibleComponent (g j)) :=
    (irreducibleComponent_mem_irreducibleComponents (g j)).1
  exact hi.isConnected.isPreconnected.subset_connectedComponent
    mem_irreducibleComponent (by rw [← he]; exact mem_irreducibleComponent)

open ConnectedComponents

def piece (x : T.X) : T.X.Opens :=
  ⟨mk ⁻¹' {mk x}, by
    have := finite_cc T.X
    have : T1Space (ConnectedComponents T.X) := by
      refine ⟨fun i => isQuotientMap_coe.isClosed_preimage.mp ?_⟩
      obtain ⟨y,rfl⟩ := surjective_coe i
      rw [connectedComponents_preimage_singleton]
      exact isClosed_connectedComponent
    exact (isOpen_discrete _).preimage continuous_coe⟩

theorem connected_piece (x : T.X) : ConnectedSpace (T.openSub (piece x)).X := by
  change ConnectedSpace ↥(mk ⁻¹' {mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent

theorem slice_comp {T' : SchFT k} (t : star k ⟶ T) (f : T ⟶ T') :
    slice X t ≫ SFT.prodMap (𝟙 _) f = slice X (t ≫ f) :=
  SFT.prod_ext (by simp [slice]) (by simp [slice])

def nsp : Pic X →+ NS X := QuotientAddGroup.mk' _

theorem finite_family (F : Pic (X.prod T)) :
    (Set.range (fun t => nsp X (pull (slice X t) F))).Finite := by
  have := finite_cc T.X
  suffices Function.FactorsThrough (fun t => nsp X (pull (slice X t) F))
      (fun t : star k ⟶ T => mk (t.hom default)) by
    obtain ⟨g,h⟩ := (Function.factorsThrough_iff _).mp this
    rw [h]
    exact (Set.finite_range g).subset (Set.range_comp_subset_range ..)
  intro t u e
  let V := piece (t.hom default)
  rw [← sub_eq_zero, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine AddSubgroup.subset_closure ⟨T.openSub V, connected_piece _,
    pull (SFT.prodMap (𝟙 _) (T.openImm V)) F,
    t.openLift V (fun x _ => by rw [Unique.eq_default x]; exact rfl),
    u.openLift V (fun x _ => by rw [Unique.eq_default x]; exact e.symm), ?_⟩
  simp only [pull_pull,slice_comp,SFT.Hom.openLift_imm]
end

omit [AnRegular] in
theorem projective_le [BoundedKernel] [Cell.HBFinite]
    [Smooth X.π] [IsProjective X.π] (s : (Sp k).pt ℂ) :
    maxDiv (Pic X) ≤ algTrivial X := by
  let A := (maxDiv (Pic X)).map (nsp X)
  have : Finite A := by
    obtain ⟨T,F,h⟩ := BoundedKernel.cover X s
    apply Set.finite_coe_iff.mpr
    apply (finite_family X F).subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨L,rfl⟩ := cl_surjective _ x
    obtain ⟨t,e⟩ := h L (maxDiv_le X s hx)
    exact ⟨t, congrArg _ e⟩
  intro x hx
  apply (QuotientAddGroup.eq_zero_iff _).mp
  let z : A := ⟨nsp X x, x,hx,rfl⟩
  refine congrArg Subtype.val (noDiv z ?_)
  intro n hn
  obtain ⟨y,hy,h⟩ := maxDiv_isDivisible.map (nsp X) n hn z z.property
  exact ⟨⟨y,hy⟩,Subtype.ext h⟩

theorem Kernels.of_hypotheses [Cell.HBFinite] [EtaleAnFacts] [ZigComparison]
    [ArtinComparison] [Analytic.Connectivity] [BoundedKernel] :
    Kernels where
  c1_zero_iff X s L := ⟨fun h =>
    (ker_divisible X s).le_maxDiv (show cl X L ∈ (picClass X s).ker from h),
    fun h => maxDiv_le X s h⟩
  projective X _ _ s := ((algTrivial_le X s).trans (ker_divisible X s).le_maxDiv).antisymm
    (projective_le X s)

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard

/-!
# A finite type family for the kernel

On smooth projective X we show the line bundles L in ker c₁
are bounded, as used for the Néron–Severi identification.

* A fixed twist H makes all these line bundles very ample.
  Indeed the curvature threshold criterion applies uniformly.
* Thus both H L and H L⁻¹ are globally generated. Use a fixed
  number of generators by the dimension lemma in Proj/Normalization.
* The Segre product of the maps they define is given by sections
  of H². Maps from X into projective space given by sections
  of a fixed line bundle are parametrized by a finite type family.
* Cut out the locus of factorization through Segre. The first
  factor pullback gives the desired family after untwisting.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open AGp.Duality (star pull pull_cl)

namespace Bounded
variable {k : Type} [Field k] {X T T' : SchFT k}

variable (X)

/-- Parameterized by a finite type k-family. -/
def Maps (P : Scheme.{0}) (C : (X.X ⟶ P) → Prop) : Prop :=
  ∃ (T : SchFT k) (f : (X.prod T).X ⟶ P), ∀ g, C g →
    ∃ t : star k ⟶ T, (slice X t).hom ≫ f = g

def Along (W : Set (X.prod T).X) : Set T.X :=
  ((SFT.snd X T).hom '' Wᶜ)ᶜ

theorem mapsInto (W : Set (X.prod T).X) (q : T' ⟶ T)
    (h : ∀ t, q.hom t ∈ Along X W) (z) :
    (SFT.prodMap (𝟙 X) q).hom z ∈ W := by
  by_contra hn
  refine h ((SFT.snd X T').hom z) ⟨_,hn,?_⟩
  simp only [← Scheme.Hom.comp_apply, ← SFT.comp_hom]
  simp

theorem of_slice (W : Set (X.prod T).X) (t : star k ⟶ T)
    (h : ∀ x, (slice X t).hom x ∈ W) (y) : t.hom y ∈ Along X W := by
  have pb : IsPullback (slice X t).hom X.π (SFT.snd X T).hom t.hom := by
    refine .of_right ?_ ?_ (X.prod_pb T)
    · rw [← SFT.comp_hom, slice, SFT.pair_fst,t.over]
      exact IsPullback.of_horiz_isIso (by simp)
    · rw [← SFT.comp_hom, slice, SFT.pair_snd]; rfl
  rintro ⟨x,hx,e⟩
  obtain ⟨u,rfl,-⟩ := Scheme.exists_preimage_of_isPullback pb x y e
  exact hx (h u)

open Scheme.IdealSheafData

theorem inKer {Y P : Scheme.{0}} [IsReduced Y] (f : Y ⟶ P) (I : P.IdealSheafData)
    (h : ∀ y, f y ∈ I.support) : I ≤ f.ker := by
  rw [← map_bot, le_map_iff_comap_le, le_bot_iff, ← support_eq_top_iff, support_comap]
  exact top_unique fun y _ => h y

variable {X}

local instance [Smooth X.π] : Smooth (SFT.snd X T).hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (X.prod_pb T) inferInstance

theorem Maps.closed [Smooth X.π] {P Q : Scheme.{0}} {C : (X.X ⟶ P) → Prop}
    (h : Maps X P C) (i : Q ⟶ P) [IsClosedImmersion i] :
    Maps X Q (fun g => C (g ≫ i)) := by
  obtain ⟨T,f,h⟩ := h
  let W := f ⁻¹' (i.ker.support : Set P)
  have hopen : IsOpen Wᶜ := (i.ker.support.isClosed.preimage f.continuous).isOpen_compl
  let I := vanishingIdeal (X := T.X) ⟨Along X W,
    ((SFT.snd X T).hom.isOpenMap _ hopen).isClosed_compl⟩
  have hI : (I.support : Set T.X) = Along X W := coe_support_vanishingIdeal _
  have hq (t) : (T.closedImm I).hom t ∈ Along X W := by
    rw [← hI, ← range_subschemeι]
    exact ⟨t,rfl⟩
  have : IsReduced (T.closedSub I).X := inferInstanceAs (IsReduced I.subscheme)
  have := Smooth.isReduced (SFT.snd X (T.closedSub I)).hom
  have hk := inKer ((SFT.prodMap (𝟙 X) (T.closedImm I)).hom ≫ f) i.ker
    (mapsInto X W _ hq)
  refine ⟨_, IsClosedImmersion.lift i _ hk, fun g hg => ?_⟩
  obtain ⟨t,ht⟩ := h _ hg
  have : IsReduced (star k).X := inferInstanceAs (IsReduced (Sp k))
  have ht' : I ≤ t.hom.ker := by
    apply inKer
    change ∀ y, t.hom y ∈ (I.support : Set T.X)
    rw [hI]
    apply of_slice
    intro x
    change f ((slice X t).hom x) ∈ (i.ker.support : Set P)
    rw [← Scheme.Hom.comp_apply, ht, i.support_ker]
    exact subset_closure ⟨_,rfl⟩
  refine ⟨t.closedLift I ht', ?_⟩
  rw [← cancel_mono i, Category.assoc, IsClosedImmersion.lift_fac, ← Category.assoc,
    ← SFT.comp_hom, slice_comp, SFT.Hom.closedLift_imm, ht]

section
variable (X) [IsProjective X.π] [QC.CohFinite.{0}]

theorem span (H : X.X.Line) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → X.X.Raw),
      (∀ j, H.Reg (b j)) ∧
      ∀ s, H.Reg s → ∃ c : ι → k, ∑ j, X.π.spCoord (c j) * b j = s := by
  let := Module.compHom H.toMod.Sections X.π.spSections
  have : Module.Finite k H.toMod.Sections :=
    QC.FiniteFor.sections (QC.CohFinite.projective X.π) H.fp
  let r : H.toMod.Sections →+ X.X.Raw :=
    ⟨⟨fun s x => s x (), rfl⟩, fun _ _ => rfl⟩
  let b := Module.finBasis k H.toMod.Sections
  refine ⟨_,inferInstance,fun j => r (b j),
    fun j => LineBundle.toMod_global.mp (b j).isGlobal,fun s hs => ?_⟩
  let u := H.toMod.sheets.mkGlobal s (LineBundle.toMod_global.mpr hs)
  refine ⟨b.repr u, ?_⟩
  change ∑ j, r ((b.repr u j) • b j) = s
  rw [← map_sum, b.sum_repr]
  rfl

theorem sections (H : X.X.Line) (κ : Type) [Finite κ] :
    ∃ (T : SchFT k) (s : κ → (X.prod T).X.Raw),
      (∀ i, ((SFT.fst X T).hom.lineMap H).Reg (s i)) ∧
      ∀ u : κ → _, (∀ i, H.Reg (u i)) → ∃ t, ∀ i, (slice X t).hom.rawMap (s i) = u i := by
  obtain ⟨ι,_,b,hb,h⟩ := span X H
  let R := MvPolynomial (κ × ι) k
  let T := SFT.aff k R
  let p := (SFT.fst X T).hom
  let q : (X.prod T).X ⟶ Sp R := (SFT.snd X T).hom
  refine ⟨T,fun i => ∑ j, q.spCoord (MvPolynomial.X (i,j)) * p.rawMap (b j),
    fun i => LineBundle.reg_sum (fun j _ =>
      ((hb j).pull p).left_mul' (q.regAt_spCoord _)),
    fun u hu => ?_⟩
  choose c hc using fun i => h _ (hu i)
  let a : R →ₐ[k] k := MvPolynomial.aeval (fun ij => c ij.1 ij.2)
  let t : star k ⟶ T := ⟨Sp.map a.toRingHom, by
    change Sp.map _ ≫ Sp.map (algebraMap k R) = 𝟙 _
    rw [← Sp.map_comp]
    rw [show a.toRingHom.comp (algebraMap k R) = RingHom.id _ from
      RingHom.ext fun x => a.commutes x, Sp.map_id]⟩
  have hp : (slice X t).hom ≫ p = 𝟙 _ := by simp [p,slice]
  have hq : (slice X t).hom ≫ q = X.π ≫ Sp.map a.toRingHom := by
    unfold q
    rw [← SFT.comp_hom, slice, SFT.pair_snd]; rfl
  refine ⟨t,fun i => ?_⟩
  rw [map_sum, ← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← Scheme.Hom.comp_spCoord, hq, Scheme.Hom.spCoord_comp_map,
    ← RingHom.comp_apply _ p.rawMap, ← Scheme.Hom.comp_rawMap, hp]
  simp [a,R]

theorem systems (H : X.X.Line) (κ : Type) [Finite κ] :
    Maps X (PSpace κ) (fun g => ∃ s, H.Generates s ∧ PSpace.HasCoords g s) := by
  obtain ⟨T,s,hs,h⟩ := sections X H κ
  let W := {z | ∃ i, IsUnit (s i z)}
  have hopen : IsOpen W := by
    simp only [W, Set.ofPred_exists]
    refine isOpen_iUnion fun i => ?_
    simp only [← (hs i).mem_unitOpen]
    exact ((X.prod T).X.unitOpen (s i)).isOpen
  have := IsProjective.isProper X.π
  have : IsProper (SFT.snd X T).hom :=
    MorphismProperty.of_isPullback (P := @IsProper) (X.prod_pb T) inferInstance
  let U : T.X.Opens := ⟨Along X W,
    ((SFT.snd X T).hom.isClosedMap _ hopen.isClosed_compl).isOpen_compl⟩
  let q := SFT.prodMap (𝟙 X) (T.openImm U)
  have v : (q.hom.lineMap ((SFT.fst X T).hom.lineMap H)).Generates
      (fun i => q.hom.rawMap (s i)) := by
    refine ⟨fun i => (hs i).pull _,fun z => ?_⟩
    obtain ⟨i,hi⟩ := mapsInto X W (T.openImm U) (fun t => t.property) z
    exact ⟨i,hi.map (q.hom.mapOs z)⟩
  refine ⟨_,v.hom,?_⟩
  rintro g ⟨u,hu,hg⟩
  obtain ⟨t,ht⟩ := h u hu.reg
  have hU : ⊤ ≤ t.hom ⁻¹ᵁ U := by
    refine fun _ _ => of_slice X W t (fun x => ?_) _
    obtain ⟨i,hi⟩ := hu.exists_isUnit x
    rw [← ht, Scheme.Hom.isUnit_rawMap] at hi
    exact ⟨i,hi⟩
  use t.openLift U hU
  refine (v.hasCoords.comp _).unique ?_
  simpa only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, ← SFT.comp_hom,
    q, slice_comp, SFT.Hom.openLift_imm,ht] using hg

end

variable (X) [Infinite k]

-- As in ProjectiveLine/HeightFacts.
lemma below_nat (d : WithBot ℕ∞) (h : d < ⊤) :
    ∃ n : ℕ, d < ↑(n : ℕ∞) := by
  induction d with
  | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
  | coe d =>
    lift d to ℕ using (WithBot.coe_lt_coe.mp h).ne
    exact ⟨d + 1, WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self d)⟩

lemma fixed_length :
    ∃ n : ℕ, ∀ L : X.X.Line, L.GloballyGenerated →
      ∃ s : Fin n → _, L.Generates s := by
  obtain ⟨n,hd⟩ := below_nat _ X.π.topologicalKrullDim_lt_top
  refine ⟨n,fun L h => ?_⟩
  obtain ⟨s,hs,h⟩ := h.cover_closed X.π (n := n) isClosed_univ fun x _ =>
    WithBot.coe_lt_coe.mp ((Scheme.height_le_dim x).trans_lt hd)
  exact ⟨s,hs,fun x => h x trivial⟩

variable [IsProjective X.π] [Smooth X.π] [QC.CohFinite.{0}]

theorem family (H : X.X.Line) :
    ∃ (T : SchFT k) (F : Pic (X.prod T)), ∀ L : X.X.Line,
      (H * L).GloballyGenerated → (H * L⁻¹).GloballyGenerated →
      ∃ t, pull (slice X t) F = cl X L := by
  obtain ⟨n,h⟩ := fixed_length X
  obtain ⟨T,f,hf⟩ := (systems X (H * H) _).closed (PSpace.segre (Fin n) (Fin n))
  refine ⟨T,cl _ ((f ≫ prod.fst).lineMap (PSpace.O1 _)) -
      pull (SFT.fst ..) (cl X H),fun L hs ht => ?_⟩
  obtain ⟨s,hs⟩ := h _ hs
  obtain ⟨t,ht⟩ := h _ ht
  obtain ⟨x,hx⟩ := hf (prod.lift hs.hom ht.hom) ⟨_,
    by simpa only [mul_mul_mul_comm H L H, mul_inv_cancel, mul_one] using hs.mul ht,
    hs.hasCoords.segre ht.hasCoords⟩
  refine ⟨x,?_⟩
  rw [map_sub, pull_cl, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
    ← Category.assoc,hx,prod.lift_fst,(cl_eq X).mpr hs.hom_lineMap]
  simp [slice]

end Bounded

open Analytic Analytic.Kahler Kodaira
open scoped ComplexOrder

theorem BoundedKernel.of_hypotheses [ChernLaws] [QC.CohFinite.{0}] [AmpleCriterion] [FSClass]
    (results : Kodaira.Results) (threshold : Kodaira.Existence) :
    BoundedKernel where
  cover X _ _ s := by
    have := IsProjective.isProper X.π
    have := CManifold.metrizableSpace_of_lindelof (X.pt s)
    obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
    obtain ⟨ω,hω⟩ := results.reference ι
    let τ := kform X s i ω
    obtain ⟨C,hC⟩ := threshold τ
    obtain ⟨n,hn⟩ := exists_nat_gt C
    let A := i.lineMap (PSpace.O1 _)
    let H := A ^ n
    obtain ⟨T,F,h⟩ := Bounded.family X H
    have hg (L : X.X.Line) (hL : X.c1 s L = 0) : (H * L).GloballyGenerated := by
      apply LineBundle.IsVeryAmple.globallyGenerated
      apply AmpleCriterion.veryAmple X s i hω hC _ (η := (n:ℂ) • τ.form)
      · exact ⟨by rw [map_smul, τ.closed, smul_zero], τ.type.smul _,
          by rw [Form.bar_smul,map_natCast,τ.real]⟩
      · change Above _ τ C
        intro _ e z hz
        rw [← sub_smul,Form.eval_smul]
        apply (τ.positive e hz).smul
        exact sub_pos.mpr (by exact_mod_cast hn)
      · have he : Represents τ.form (X.c1 s A) := FSClass.represents X s i hω
        rw [Represents] at he ⊢
        rw [X.c1_mul,hL,add_zero,X.c1_pow,map_nsmul,map_nsmul,
          Form.integralClass_smul _ τ.closed, he, Nat.cast_smul_eq_nsmul]
    exact ⟨T,F,fun L hL => h L (hg _ hL)
      (hg _ (by rw [X.c1_inv,hL,neg_zero]))⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard

/-!
# Lefschetz over subfields

For a smooth projective X over an algebraically closed subfield k of
ℂ, we still realize every integral Betti class lying in F¹ by a line
bundle on X. We algebraize over ℂ and then spread to a connected
k-family (enough to do for very ample line bundles).
-/

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace Extension
open Spread

variable {k : Type} [Field k] (X : SchFT k)

section
variable (k) (K : Type) [Field K] [Algebra k K]

abbrev Ix := WithTop (Finset K)

abbrev source := (RingTower.fg k K).spec

def proj (i : Ix K) : (source k K).obj i ⟶ Sp k :=
  WithTop.recTopCoe (Sp.map (algebraMap k K))
    (fun s => Sp.map (algebraMap k (Algebra.adjoin k (s : Set K)))) i

theorem natural : (source k K).Natural (.const _ (Sp k)) (proj k K) := by
  classical
  intro i j h
  change (source k K).map h ≫ proj k K i = proj k K j ≫ 𝟙 _
  rw [Category.comp_id]
  induction i using WithTop.recTopCoe with
  | top =>
    obtain rfl : j = ⊤ := top_le_iff.mp h
    simp
    exact Category.id_comp _
  | coe i => induction j using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm

variable {k}
abbrev opp := Sp.map (algebraMap k K)

theorem spreads {ι : Type} [Finite ι] (f : (X.baseChange (opp K)).X ⟶ PSpace ι) :
    ∃ (T : SchFT k) (_ : ConnectedSpace T.X) (g : (X.prod T).X ⟶ PSpace ι)
      (t : Sp K ⟶ T.X) (q : (X.baseChange (opp K)).X ⟶ (X.prod T).X),
      q ≫ g = f ∧ t ≫ T.π = opp K ∧
      q ≫ (SFT.fst X T).hom = (X.cart (opp K)).hom ∧
      q ≫ (SFT.snd X T).hom = (X.baseChange (opp K)).π ≫ t := by
  classical
  have hx := Tower.cartesian_const (I := Ix K) X.π
  let V := Tower.pb hx.natural (natural k K)
  have : V.Good := (hx.pb_snd (natural k K)).good_of_qcqs
    (fun i => inferInstance) (fun i => inferInstance)
  have := isFP_PSpace ι
  obtain ⟨i,hi,he⟩ := eventually_stages.mp <| V.descends_map
    (WithTop.coe_ne_top (a := (∅ : Finset K))) (terminal.from (PSpace ι))
    (terminal.from _) f (Subsingleton.elim ..)
  obtain ⟨_,g,hg,-⟩ := he i le_rfl
  obtain ⟨s,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  let A := Algebra.adjoin k (s : Set K)
  have : Algebra.FiniteType k A := RingTower.finiteType_fg k K s
  let T := SFT.aff k A
  let h : (↑s : Ix K) ≤ ⊤ := le_top
  refine ⟨T,inferInstanceAs (ConnectedSpace (Sp A)),g,(source k K).map h,V.map h,hg,
    (natural k K h).trans (Category.comp_id _),
    (Tower.natural_pb_fst hx.natural (natural k K) h).trans (Category.comp_id _),
    Tower.natural_pb_snd hx.natural (natural k K) h⟩

end

open Betti Analytic
variable {K : Type} [Field K] [Algebra k K]
    {s : (Sp k).pt ℂ} {z : (Sp K).pt ℂ} (e : (opp K).pt z = s)

local notation "u" => opp (k := k) K
local notation "Y" => X.baseChange u

def homeo : (Y).pt z ≃ₜ X.pt s := (X.cart u).pb.anHomeomorph e

variable [ChernLaws] [Connectivity] [AnRegular] [IsAlgClosed k]

theorem descends_straight {ι : Type} [Finite ι] (f : (Y).X ⟶ PSpace ι) :
    ∃ M, (Y).c1 z (f.lineMap (PSpace.O1 _)) =
      pullH ℤ (homeo X e) 2 (X.c1 s M) := by
  obtain ⟨T,_,g,t,q,qg,ht,hfst,hsnd⟩ := spreads X K f
  let N := g.lineMap (PSpace.O1 _)
  have e' : q ≫ (X.prod T).π = (Y).π ≫ u := by
    rw [← (SFT.fst X T).over, ← Category.assoc,hfst]
    exact (X.cart u).pb.w
  let a : T.pt s := ⟨t.pt z, by rw [← Scheme.pt.pt_comp,ht,e]⟩
  obtain ⟨p,-⟩ := (Connectivity.dense_rat T s).exists_mem_open
    isOpen_univ ⟨a,trivial⟩
  let b := T.sectionEquiv p
  let Q : C((Y).pt z,(X.prod T).pt s) :=
    ⟨_,q.continuous_anSq u e' e⟩
  have eq : Q = (slicePt X s a).comp (homeo X e) := by
    refine DFunLike.ext _ _ fun x => ?_
    apply (X.prodPtHomeo T s).injective
    change (_,_) = (X.prodPtHomeo T s) ((X.prodPtHomeo T s).symm (homeo X e x,a))
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (SFT.fst X T).hom.pt (q.pt x.val) = (X.cart u).hom.pt x.val
      rw [← Scheme.pt.pt_comp,hfst]
    · change (SFT.snd X T).hom.pt (q.pt x.val) = t.pt z
      rw [← Scheme.pt.pt_comp,hsnd,Scheme.pt.pt_comp,x.property]
  use (slice X b).hom.lineMap N
  rw [X.c1_pull, ← qg, Scheme.Hom.comp_lineMap]
  change (Y).c1 z (q.lineMap N) = _
  rw [show (Y).c1 z (q.lineMap N) = pullH ℤ Q 2 _ from
    ChernLaws.pull_sq (Y) _ q u e' e N,
    eq, pullH_comp_apply, ← slicePt_star,
    pullH_eq_of_homotopic _ (slicePt_homotopic X s a (b.pt (SFT.basePt s)))]

omit [Connectivity] [AnRegular] [IsAlgClosed k] in
theorem c1_mem [IsQuasiProjective X.π] (s : (Sp k).pt ℂ)
    (C : AddSubgroup (cohom ℤ (X.pt s) 2))
    (h : ∀ (ι : Type) [Finite ι] (f : X.X ⟶ PSpace ι),
      X.c1 s (f.lineMap (PSpace.O1 _)) ∈ C) (L) :
    X.c1 s L ∈ C := by
  have hh {M : X.X.Line} (hM : M.IsVeryAmple X.π) : X.c1 s M ∈ C := by
    obtain ⟨_,_,f,_,e⟩ := hM
    rw [← X.c1_eq s e]
    exact h _ f
  obtain ⟨H,hH⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨n,h₁,h₂⟩ := ((hH.eventually_isVeryAmple_mul L X.π).and
    (hH.eventually_isVeryAmple X.π)).exists
  simpa only [X.c1_mul, add_sub_cancel_left] using C.sub_mem (hh h₁) (hh h₂)

theorem descends [IsQuasiProjective (Y).π] (L) :
    ∃ M, (Y).c1 z L = pullH ℤ (homeo X e) 2 (X.c1 s M) := by
  let r := (pullH ℤ (homeo X e : C((Y).pt z,X.pt s)) 2).toAddMonoidHom.comp (picClass X s)
  have h := c1_mem (Y) z r.range (fun _ _ f =>
    let ⟨M,h⟩ := descends_straight X e f
    ⟨cl X M,h.symm⟩) L
  obtain ⟨p,h⟩ := h
  obtain ⟨M,rfl⟩ := cl_surjective X p
  exact ⟨M,h.symm⟩

end Extension

open Extension Analytic Betti Geo

variable {k : Type} [Field k] [IsAlgClosed k] [AnRegular] [ChernLaws] [Connectivity]
    [Algebraization] [HodgeComparison]
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] (s : k →+* ℂ)

theorem lefschetz (x : cohom ℤ (X.pt (Sp.pt s)) 2) :
    InF1 X s x ↔ ∃ L, X.c1 (Sp.pt s) L = x := by
  rw [analytic_criterion]
  refine ⟨?_,fun ⟨L,h⟩ => ⟨_,h⟩⟩
  rintro ⟨L,rfl⟩
  let := s.toAlgebra
  let Y := X.baseChange (opp ℂ)
  have sq := (X.cart (opp ℂ)).pb
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  have : IsProjective Y.π :=
    MorphismProperty.of_isPullback (P := @IsProjective) sq inferInstance
  have := IsProjective.isQuasiProjective Y.π
  have e : (opp ℂ).pt cxPt = Sp.pt s := by
    rw [opp,cxPt,Sp.map_pt,Sp.toRingHom_pt]
    rfl
  let g := homeo X e
  let f : C(Y.pt cxPt,X.pt (Sp.pt s)) := g
  have hf : ∀ y, HolAt f y :=
    sq.regAt_anHomeomorph e
  obtain ⟨N,hN⟩ := Algebraization.exists_line Y
    ((HolSheaf.map f hf).lineMap L)
  obtain ⟨M,hM⟩ := descends X e N
  refine ⟨M,(pullH_bijective ℤ f g.isHomeomorph 2).injective ?_⟩
  exact hM.symm.trans ((c1Hol_eq hN).trans (c1Hol_pull _ hf
    (Y.bettiRegular _) (X.bettiRegular _) _))

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
