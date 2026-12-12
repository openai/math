module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.EC.WeilTheory
public import OAI.NumberTheory.Transcendence.Modularity.EC.LiftTheory
public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceSpec
import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCompact
import Mathlib.RingTheory.Flat.TorsionFree
import OAI.NumberTheory.Transcendence.Modularity.LLC.BSmooth

/-!
# Full-level model: assembly

The final ingredient is local geometry after base change to the strict DVR.
Interior regularity was proved in `Rigid`. Here:

* Normality after base change follows by the codimension-one criterion.
* Smoothness over the volume base at ordinary interior points (also all
  interior points in prime-to-q level): the cyclotomic uniformizer
  pulls back to a regular parameter by our formula for q.
* Deck maps for change of level preserving q-depth are étale at interior
  points: regular surfaces, injective on tangents by moduli interpretation.

We only need local results for closed special points.

Finally we discharge Model given EC inputs and surface theory.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

namespace ModelProof.Compact

open ModelSpec

variable {m n : Lvl} {q : Nat.Primes}

-- Argument as in LLC.B.Parameters (Params.fiber_regular)
lemma regular_quot {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hd : ringKrullDim A = 2) {x y : A} (he : maximalIdeal A = Ideal.span {x,y}) :
    IsRegularLocalRing (A ⧸ Ideal.span {x}) := by
  have hx : x ∈ maximalIdeal A := he.symm ▸ Ideal.subset_span (Set.mem_insert ..)
  have : IsLocalRing (A ⧸ Ideal.span {x}) :=
    quotient_of_ne_top _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  apply le_trans (b := 1)
  · rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, he,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      Ideal.Quotient.mk_singleton_self, Ideal.span_insert_zero]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (R := A ⧸ Ideal.span {x})
      (Set.finite_singleton ((Ideal.Quotient.mk (Ideal.span {x})) y))).trans (by simp)
  · apply (WithBot.add_le_add_iff_right' (c := 1) (by decide) (by decide)).mp
    change (2 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Ideal.span {x}) + 1
    rw [← Finset.coe_singleton x, ← hd]
    simpa using ringKrullDim_le_ringKrullDim_quotient_add_card {x}
      (by simpa [ringJacobson_eq_maximalIdeal] using hx)

variable {R k : Type} [CommRing R] [Field k]
variable {C : Compact m} {x : C.X.pt k} {α : Mark m k}

abbrev O (x : C.X.pt k) (r : R →+* k) := (Fiber C.X R).Os (Fiber.point x r).support

variable [IsDomain R] [IsDiscreteValuationRing R] {r : R →+* k}

lemma coheight (b : Base q r) (x : C.X.pt k) :
    Order.coheight (Fiber.point x r).support = 2 :=
  coheight_finite_closed (lineBase R C.j) (IsDiscreteValuationRing.not_isField R) _
    (Chart.Interior.closed (Fiber.snd _ _) _ (by
      rw [Fiber.snd_point, Sp.toRingHom_pt]; exact b.surjective))

lemma char_zero_O (b : Base q r) (x : C.X.pt k) : CharZero (O x r) := by
  let y := (Fiber.point x r).support
  let := ((Fiber.snd _ _).pt ((Fiber C.X R).ptOs y)).toRingHom.toAlgebra
  have : Module.Flat R (O x r) := os_flat _ y
  have := char_zero b
  exact ⟨fun a c h => Nat.cast_injective
    (FaithfulSMul.algebraMap_injective R (O x r) (by simpa))⟩

def RegularCase (q : Nat.Primes) (α : Mark m k) : Prop :=
  m.depth q = 0 ∨ ∃ P : α.E.Pt, P ≠ 0 ∧ (q:ℕ) • P = 0

lemma RegularCase.iso {β : Mark m k} (h : RegularCase q α) (e : α.Iso β) :
    RegularCase q β := by
  rcases h with h | ⟨P,hn,hz⟩
  · exact .inl h
  · exact .inr ⟨e.iso.pt P, (map_ne_zero_iff _ e.iso.pt.injective).mpr hn,
      by rw [← map_nsmul,hz,map_zero]⟩

variable [Surface.Theory] [EC.LiftTheory]

lemma regular_chart (b : Base q r) (h : C.Models x α) :
    IsRegularLocalRing (O x r) ∧
    ∃ a c : O x r, maximalIdeal (O x r) = Ideal.span {a,c} ∧
      (RegularCase q α → Associated ((q:ℕ):O x r) (a ^ Vol.ram q m)) := by
  obtain ⟨B,y,hy,⟨d⟩⟩ := h
  let inc := Fiber.xmap R (B.inc ≫ B.switch C)
  have he : inc (Fiber.point y r).support = (Fiber.point x r).support := by
    unfold inc
    rw [← Scheme.pt.support_pt, Fiber.xmap,Fiber.map_point,Scheme.pt.pt_comp,hy,
      ← Scheme.pt.pt_comp,switch_back,RingHom.comp_id]
    rfl
  obtain ⟨e⟩ : Nonempty (B.D.O y r ≃+* O x r) := by
    unfold O
    rw [← he]
    exact ⟨(RingEquiv.ofBijective _ (inc.bijective_mapOs_flat _)).symm⟩
  have := B.D.regular_O b y
  have := IsRegularLocalRing.isDomain (B.D.O y r)
  have := char_zero_O b x
  have : CharZero (B.D.O y r) :=
    ⟨fun _ _ h => Nat.cast_injective (R := O x r) (by simpa using congrArg e h)⟩
  obtain ⟨a,c,hac,ha⟩ := B.D.parameters_O b y
  refine ⟨.of_ringEquiv e,e a,e c,?_,fun hr => by simpa using (ha (hr.iso d.symm)).map e⟩
  rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective,hac,
    Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  rfl

lemma regular (b : Base q r) (h : C.Models x α) :
    IsRegularLocalRing (O x r) :=
  (regular_chart b h).1

/-! ## Normality -/

section generic

omit [Surface.Theory] [EC.LiftTheory]

lemma generic_good {K : Type} [Field K] [CharZero K] (z : Fiber C.X K) :
    Surface.NormalAt (Fiber C.X K) z := by
  have : Smooth (Fiber.snd C.X K) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (Fiber.isPullback_bmap _ (algebraMap ℚ K)) (smooth_generic C.j C.normal)
  have := regular_Sp (Fiber.snd _ _ z)
  have := ((Fiber.snd _ _).smoothAt z).regular
  exact normal_regular _

end generic

/-! Points of low codimension over the closed point specialize to the interior. -/

variable [IsAlgClosed k]

omit [Surface.Theory] [EC.LiftTheory] in
lemma specialize (z : Fiber C.X k) (hz : ¬ IsClosed {z}) :
    ∃ a : C.X.pt k, z ⤳ Fiber.ofPt a ∧ ∃ j, C.j.pt a = POne.fin j := by
  have hgt : Order.height z ≠ 0 := by
    rw [Ne,Order.height_eq_zero]
    intro h
    apply hz
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have : y ≤ z := specializes_iff_mem_closure.mpr hy
    exact (Specializes.antisymm (h this) this).eq
  have hm : IsMax (lineBase k C.j z) := by
    rw [← Order.coheight_eq_zero,coheight_map]
    have := dim_finite (lineBase k C.j) z
    by_contra h
    exact (show ¬((1:ℕ∞)+1 ≤ 1) by decide) ((add_le_add
      (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hgt))
      (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h))).trans_eq this)
  let U := Fiber.fst C.X k ⁻¹ᵁ (C.j ⁻¹ᵁ POne.aff)
  have hz' : z ∈ U := by
    apply (lineBase_mem C.j z 0).mp
    have htop : lineBase k C.j z = genericPoint _ :=
      (Specializes.antisymm (hm (genericPoint_specializes _)) (genericPoint_specializes _)).eq
    rw [htop]
    exact (genericPoint_specializes _).mem_open (ProjectiveLine.chart _ _).isOpen
      ((ProjectiveLine.lands_ofPoly k 0).mem Classical.ofNonempty)
  obtain ⟨a,ha,hU⟩ := Fiber.exists_ofPt_mem (Z := closure {z} ∩ U)
    ⟨z,subset_closure rfl,hz'⟩ (isClosed_closure.isLocallyClosed.inter U.isOpen.isLocallyClosed)
  refine ⟨a,specializes_iff_mem_closure.mpr ha,(POne.support_mem _).mp ?_⟩
  rw [Scheme.pt.support_pt, ← Fiber.fst_ofPt]
  exact hU

omit [Surface.Theory] [EC.LiftTheory] [IsAlgClosed k] in
lemma not_unit (b : Base q r) : ¬ IsUnit ((q:ℕ):k) := by
  rw [Chart.Interior.base_zero b]
  exact not_isUnit_zero

open scoped nonZeroDivisors

lemma normal_DVR (b : Base q r) (hm : Safe q m) : Surface.IsNormal (Fiber C.X R) := by
  have := char_zero b
  apply Surface.Theory.normal (lineBase R C.j)
  intro z hz
  rcases dvr_cases (Fiber.snd _ _ z) with h | h
  · let K := FractionRing R
    let i := algebraMap R K
    have e : Fiber.snd _ _ z = (Sp.pt i).support :=
      PrimeSpectrum.ext (by rw [h,Sp.support_asIdeal_field,Sp.toRingHom_pt,
        (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)])
    obtain ⟨y,rfl,_⟩ := Scheme.exists_preimage_of_isPullback (Fiber.isPullback_bmap C.X i)
      z (closedPoint K) e
    have : Flat (Sp.map i) := Flat.SpecMap_iff.mpr
      (show i.Flat from RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ R⁰))
    exact normal_of_flat _ _ (generic_good y)
  · have e : Fiber.snd _ _ z = (Sp.pt r).support :=
      PrimeSpectrum.ext (by rw [h,Sp.support_asIdeal_field,Sp.toRingHom_pt,
        ker_eq_maximalIdeal r b.surjective])
    obtain ⟨y,rfl,_⟩ := Scheme.exists_preimage_of_isPullback (Fiber.isPullback_bmap C.X r)
      z (closedPoint k) e
    have : IsClosedImmersion (Sp.map r) := IsClosedImmersion.spec_of_surjective _ b.surjective
    have hy : ¬ IsClosed {y} := by
      intro h
      rw [coheight_finite_closed (lineBase R C.j) (IsDiscreteValuationRing.not_isField R) _
        (by simpa using (Fiber.bmap C.X r).isClosedMap _ h)] at hz
      exact (show ¬((2:ℕ∞) ≤ 1) by decide) hz
    obtain ⟨a,hs,_,ha⟩ := specialize y hy
    obtain ⟨_,ha⟩ := exists_mark (hm.good (not_unit b)) ha
    have := regular b ha
    refine normal_generalize ?_ (hs.map (Fiber.bmap C.X r).continuous)
    rw [Fiber.ofPt, ← Scheme.pt.support_pt, Fiber.bmap, Fiber.map_point,
      RingHom.id_comp]
    exact normal_regular (Fiber.point a r).support

/-! ## Smoothness -/

-- Residue of a k-point; cf. `perfect` in LLC.B.Parameters
omit [Surface.Theory] [EC.LiftTheory] in
lemma at_point (b : Base q r) {Y : Scheme} (s : Y ⟶ Sp R)
    (p : Y.pt k) (hp : (s.pt p).toRingHom = r) :
    (s p.support).asIdeal = Ideal.span {((q:ℕ):R)} ∧ PerfectField (Y.residueField p.support) := by
  refine ⟨by rw [← Scheme.pt.support_pt, Sp.support_asIdeal_field, hp,
    ker_eq_maximalIdeal r b.surjective, b.uniformizer], ?_⟩
  have h : p.evalRes.comp (s.pt (Y.ptRes p.support)).toRingHom = r := by
    rw [← Sp.toRingHom_map, ← Scheme.pt.pt_map, p.ptRes_map_evalRes, hp]
  have := IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective p.evalRes
    ⟨p.evalRes.injective,Function.Surjective.of_comp (show Function.Surjective (_ ∘ _) from h ▸ b.surjective)⟩).symm
  infer_instance

lemma smooth_DVR [EC.WeilTheory] (b : Base q r) (h : C.Models x α)
    (hr : RegularCase q α) :
    (Fiber.xmap R C.volume).SmoothAt (Fiber.point x r).support := by
  let f := Fiber.xmap R C.volume
  have : IsProper C.volume := (IsProper.comp_iff (g := toZ _)).mp (by rw [comp_toZ]; infer_instance)
  have : IsProper f := Fiber.xmap_property @IsProper _ _ inferInstance
  have : Flat f := Fiber.xmap_property @Flat _ _ (Vol.flat _)
  let y := (Fiber.point x r).support
  let z := f y
  let V := Fiber (Sp (Cyclo m)) R
  obtain ⟨hz,hp⟩ : (Fiber.snd _ _ z).asIdeal = Ideal.span {((q:ℕ):R)} ∧
      PerfectField (V.residueField z) :=
    at_point b (Fiber.snd _ _) (f.pt (Fiber.point x r))
      (by simp [f,Fiber.xmap])
  apply f.smoothAt_of_regular_quotient y hp
  obtain ⟨_,a,c,hac,ha⟩ := regular_chart b h
  obtain ⟨_,_⟩ := normal_regular y
  have := char_zero b
  have he (v : Vol m (O x r)) : Ideal.span {Vol.param q v} = Ideal.span {a} :=
    Ideal.span_singleton_eq_span_singleton.mpr ((Associated.pow_iff (Vol.ram_pos q).ne').mp
      ((v.associated_pow_param q).trans (ha hr)))
  rw [Vol.unif_maximal z q hz, Ideal.map_span, Set.image_singleton,
    Vol.unif, Vol.map_param, Vol.map_param, he]
  refine regular_quot ?_ hac
  exact (ringKrullDim_stalk_eq_coheight y).trans
    (by unfold y; rw [coheight b]; norm_cast)

/-! ## Deck étaleness

By the étaleness criterion it suffices to show injectivity on tangent
spaces. More generally, over a local hom of local rings the source
interior point is determined by its specialization and its deck image,
if the ratio of levels is invertible: two markings that agree via a
specified isomorphism on the lower level, and after specialization, are
equal via that same isomorphism.
-/

variable {B : Compact n}

lemma deck_rigid (h : m ≤ n) (g : GLMark m)
    {S T : Type} [CommRing S] [CommRing T] (i : S →+* T) [IsLocalHom i]
    (hu : IsUnit (((n:ℕ)/m:ℕ):S))
    {p p' : B.X.pt S} (hi : p.map i = p'.map i)
    (hd : (B.deck C h g).pt p = (B.deck C h g).pt p')
    {a} (ha : C.Models ((B.deck C h g).pt p) a) : p = p' := by
  have hg := ha.good.mono h
  have hj := ha.eq_j
  obtain ⟨b,hb⟩ := exists_mark hg (x := p) (a := a.E.j)
    (by rwa [← Scheme.pt.pt_comp,deck_j] at hj)
  rw [hd, ← Scheme.pt.pt_comp, deck_j] at hj
  obtain ⟨b',hb'⟩ := exists_mark hg hj
  have h1 := hb.deck C h g ha.good
  obtain ⟨e⟩ := h1.iso_nonempty (hd.symm ▸ hb'.deck C h g ha.good)
  obtain ⟨f⟩ := (hb.map i).iso_nonempty (hi.symm ▸ hb'.map i)
  have he : e.iso.map i = f.iso :=
    congrArg Mark.Iso.iso ((h1.map i).iso_eq (e.map i) (actIso h g f))
  have hi' : (b.transport e.iso).map i = b'.map i := by rw [Mark.map_transport,he,f.transport]
  have hh := hb.iso (b.isoTransport e.iso)
  rw [equal_of_restrict i hi' (Lvl.dvd_iff_le.mpr h) hu
    (change_injective g e.transport)] at hh
  exact hh.unique hb'

open Scheme.Hom.Tangent
open scoped DualNumber

variable (C)

omit [IsAlgClosed k] in
lemma deck_DVR (b : Base q r) (h : m ≤ n) (g : GLMark m)
    (hm : Safe q m) (eq : m.depth q = n.depth q)
    {y : B.X.pt k} {a} (hy : B.Models y a) :
    (Fiber.xmap R (B.deck C h g)).EtaleAt (Fiber.point y r).support := by
  let d := B.deck C h g
  let z := Fiber.point y r
  let f := Fiber.xmap R d
  have he : f.pt z = Fiber.point (d.pt y) r := Fiber.map_point ..
  have hf : f z.support = (Fiber.point (d.pt y) r).support := congrArg Scheme.pt.support he
  have ha := hy.deck C h g (hm.good (not_unit b))
  refine Surface.Theory.etaleAt f z ?_ (by rw [hf]; exact regular b ha)
    (by rw [hf,coheight b,coheight b])
  have hu : IsUnit (((n:ℕ)/m:ℕ):k) :=
    (Lvl.isUnit_of_residue (not_unit b)).mpr ((Lvl.depth_eq_iff_of_le h).mp eq)
  constructor
  intro v w
  have ht (t : f.Tangent z) :
      d.pt ((Fiber.fst _ _).pt t.dualPt) = (d.pt y).map (algebraMap k k[ε]) := by
    rw [← Scheme.pt.pt_comp, ← (Fiber.isPullback_xmap R d).w, Scheme.pt.pt_comp,
      t.pt_dualPt, he, Scheme.pt.pt_map, Fiber.fst_point]
  apply dualPt_injective
  refine (Fiber.isPullback_xmap R d).pt_ext (v.pt_dualPt.trans w.pt_dualPt.symm) ?_
  exact deck_rigid h g (DualNumber.red k) (by simpa using hu.map (algebraMap k k[ε]))
    (by rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map,v.map_red_dualPt,w.map_red_dualPt])
    ((ht v).trans (ht w).symm) ((ht v).symm ▸ ha.map (algebraMap k k[ε]))

end ModelProof.Compact

/-! ## Model laws -/

namespace ModelProof.Compact

open ModelSpec

variable [Surface.Theory] [EC.LiftTheory] [EC.WeilTheory]
variable {m : Lvl} (C : Compact m)

def stage : Stage m where
  X := C.X
  jm := C.j
  volume := C.volume
  models := C.Models

lemma full : Full C.stage where
  nonempty := inferInstanceAs (Nonempty C.X)
  of_full hu _ ha := C.of_full hu ha
  of_onto h _ ha := C.of_onto h ha

lemma laws : Laws C.stage where
  finite := C.finite
  flat := C.flat
  normal := C.normal
  good := Models.good
  fin := Models.eq_j
  exists_mark h _ _ := exists_mark h
  map := Models.map
  unique := Models.unique
  iso := Models.iso
  iso_unique := Models.iso_unique
  onto h := (Models.adm h).onto
  full h := (Models.adm h).full
  weil {K} _ {x α} h ht :=
    C.vol_gen ((C.max_iff x).mpr (by rwa [Models.eq_j h,POne.fin_generic])) h
  special b hm :=
    { normal := normal_DVR b hm
      regular := regular b
      smooth := smooth_DVR b }

def family : Family where
  stage m := (standard m).stage
  deck h g := (standard _).deck (standard _) h g

lemma familyLaws [EC.LevelWeilTheory] : FamilyLaws family where
  laws m := (standard m).laws
  deck_jm _ _ := deck_j ..
  deck_volume _ _ := deck_volume ..
  deck_self _ := deck_self _
  deck_comp _ _ _ _ := deck_comp ..
  deck_surjective h g := (inferInstance : Surjective ((standard _).deck (standard _) h g))
  model_deck ha h g := Models.deck ha (standard _) h g
  deck_etale b _ _ h g hm eq _ _ := deck_DVR (standard _) b h g hm eq

end ModelProof.Compact

public theorem Model.assemblyStep
    [Surface.Theory] [EC.LiftTheory] [EC.WeilTheory] [EC.LevelWeilTheory] :
    Model where
  exists_family := ⟨ModelProof.Compact.family, ModelProof.Compact.familyLaws,
    fun m => (ModelProof.Compact.standard m).full⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC
