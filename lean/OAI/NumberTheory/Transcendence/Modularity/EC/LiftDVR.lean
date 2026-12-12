module

public import OAI.NumberTheory.Transcendence.Modularity.EC.LiftTheory
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import OAI.NumberTheory.Transcendence.Modularity.EC.LiftNil
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Extension of homomorphisms over a DVR

We work at the vertical generic point of E. There, valuative
properness gives the extension. The key is to promote it to
a global extension solely from this. We use fpqc descent
along the following covering of E: each point is a difference
of two points lying over this local scheme.

Also: assembly of `LiftTheory`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.EC
namespace LiftDVR

variable {R : Type} [CommRing R] {E F : EC R}
variable {K : Type} [Field K] [Algebra R K]

local notation "ι" => algebraMap R K
variable {X : Scheme.{0}}

structure Extends (φ : (E.map ι).Hom (F.map ι)) (p : X ⟶ E.scheme.X)
    (g : X ⟶ F.scheme.X) : Prop where
  base : g ≫ F.scheme.π = p ≫ E.scheme.π
  generic {T : Type} [CommRing T] (x : X.pt T) (i : K →+* T) (P) :
    p.pt x = E.lift (i.comp ι) P → g.pt x = F.lift (i.comp ι) (φ.act i P)

section descent

variable [IsFractionRing R K]
  {φ : (E.map (algebraMap R K)).Hom (F.map (algebraMap R K))}
  {p : X ⟶ E.scheme.X} {g : X ⟶ F.scheme.X}
lemma descend [Flat p] [QuasiCompact p] [Surjective p] (h : Extends φ p g) :
    ∃ f : E.Hom F, f.map ι = φ := by
  -- descent datum
  have compat : pullback.fst p p ≫ g = pullback.snd p p ≫ g := by
    have : IsSchemeTheoreticallyDominant (Sp.map ι) :=
      dense_specMap _ (IsFractionRing.injective R K)
    let r := pullback.fst p p ≫ p ≫ E.scheme.π
    let a := pullback.fst r (Sp.map ι)
    apply ext_of_dense F.scheme.π _ a
    · apply Scheme.Hom.ext_pt
      intro T _ z
      obtain ⟨i, hi⟩ : ∃ i, (pullback.snd r (Sp.map ι)).pt z = Sp.pt i :=
        ⟨_, (Sp.pt_toRingHom _).symm⟩
      obtain ⟨P, hP⟩ := E.lift_surj (i.comp ι) (p.pt ((pullback.fst p p).pt (a.pt z))) (by
        rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp]
        change r.pt (a.pt z) = _
        rw [(IsPullback.of_hasPullback ..).pt_comm z, hi]
        exact Scheme.pt.ext (Sp.map_comp ..).symm)
      rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, h.generic _ i P hP.symm,
        Scheme.pt.pt_comp, Scheme.pt.pt_comp,
        h.generic _ i P (by rw [hP]; exact ((IsPullback.of_hasPullback ..).pt_comm _).symm)]
    · rw [Category.assoc, Category.assoc, h.base, pullback.condition_assoc]
  obtain ⟨l, hl⟩ : ∃ l, p ≫ l = g :=
    ⟨_, EffectiveEpi.fac p g fun a b e => by
      simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
        pullback.lift a b e ≫= compat⟩
  let u : E.scheme ⟶ F.scheme :=
    ⟨l, by rw [← cancel_epi p, ← Category.assoc, hl, h.base]⟩
  have eq : E.bc ι ≫ u.hom = φ.mor.hom ≫ F.bc ι := by
    rw [← cancel_epi (pullback.fst (E.bc ι) p)]
    change _ ≫ _ ≫ l = _
    rw [pullback.condition_assoc, hl]
    apply Scheme.Hom.ext_pt
    intro T _ z
    obtain ⟨i, P, hP⟩ := (E.map ι).exists_lift ((pullback.fst (E.bc ι) p).pt z)
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Scheme.pt.pt_comp, ← hP,
      ← Hom.lift_act, F.bc_lift]
    apply h.generic
    rw [← (IsPullback.of_hasPullback ..).pt_comm, ← hP, E.bc_lift]
  have act {T : Type} [CommRing T] (i : K →+* T) (P) :
      mapOn u (i.comp ι) P = φ.act i P := by
    apply F.lift_injective (i.comp ι)
    erw [lift_mapOn, ← E.bc_lift, ← Scheme.pt.pt_comp, eq, Scheme.pt.pt_comp,
      ← Hom.lift_act, F.bc_lift]
  have zero : mapOn u (RingHom.id R) 0 = 0 := by
    apply Pt.map_injective (IsFractionRing.injective R K)
    dsimp only
    rw [← mapOn_map, Pt.map_zero, Pt.map_zero]
    exact (act (RingHom.id K) 0).trans (map_zero _)
  exact ⟨Hom.ofPointed u zero, Hom.ext fun i P => (Hom.map_act ..).trans (act i P)⟩

end descent

section differences
variable {A : Type} [CommRing A]

structure Difference (r : Sp A ⟶ Sp R) (u : Sp A ⟶ E.scheme.X)
    (p : Limits.pullback r r ⟶ E.scheme.X) : Prop where
  base : p ≫ E.scheme.π = pullback.fst r r ≫ r
  sub {T : Type} [CommRing T] (z : (Limits.pullback r r).pt T) (i : R →+* T) (P Q) :
    u.pt ((pullback.fst r r).pt z) = E.lift i P →
    u.pt ((pullback.snd r r).pt z) = E.lift i Q →
    p.pt z = E.lift i (P - Q)

lemma difference {r : Sp A ⟶ Sp R} {u : Sp A ⟶ E.scheme.X}
    (hu : u ≫ E.scheme.π = r) :
    ∃ p, Difference r u p ∧ (Flat u → Flat p) := by
  obtain ⟨a, B, hu'⟩ := E.exists_lift ⟨u⟩
  obtain rfl : r = Sp.map a := hu.symm.trans (congrArg Scheme.pt.hom
    (show E.scheme.π.pt ⟨u⟩ = Sp.pt a by rw [← hu', E.π_lift]))
  let f := pullback.fst (Sp.map a) (Sp.map a)
  let g := pullback.snd (Sp.map a) (Sp.map a)
  obtain ⟨l, h₁, h₂⟩ : ∃ l, l ≫ E.bc a = f ≫ u ∧ l ≫ (E.map a).scheme.π = g :=
    ⟨_, (E.pullback a).lift_fst _ _ (by rw [Category.assoc, hu, pullback.condition]),
      (E.pullback a).lift_snd ..⟩
  refine ⟨l ≫ (translate (-B)).hom ≫ E.bc a, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, bc_π, SFT.Hom.over_assoc,
      ← Category.assoc, h₂, pullback.condition]
  · intro T _ z i P Q hP hQ
    obtain ⟨j, D, hD⟩ := (E.map a).exists_lift (l.pt z)
    have eP : E.lift (j.comp a) D = E.lift i P := by
      rw [← E.bc_lift, hD, ← Scheme.pt.pt_comp, h₁, Scheme.pt.pt_comp, hP]
    obtain rfl : j.comp a = i := Sp.ptEquiv.symm.injective
      (show Sp.pt _ = Sp.pt i by rw [← E.π_lift (j.comp a) D, eP, E.π_lift])
    obtain rfl := E.lift_injective _ eP
    obtain rfl : Q = B.map j := E.lift_injective _ (by
      unfold g at h₂
      rw [← map_lift, hu', ← hQ, ← h₂, Scheme.pt.pt_comp, ← hD, π_lift]
      rfl)
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, ← hD, ← lift_mapOn, mapOn_translate,
      Pt.map_neg, E.bc_lift]
    exact congrArg (E.lift (j.comp a)) (sub_eq_add_neg D (B.map j)).symm
  · intro hf
    have : Flat (Sp.map a) := by rw [← hu]; infer_instance
    have : Flat (E.bc a) := MorphismProperty.of_isPullback (P := @Flat) (E.pullback a).flip this
    have sq : IsPullback l f (E.bc a) u :=
      .of_right (by rw [h₂, hu]; exact (IsPullback.of_hasPullback ..).flip)
        h₁ (E.pullback a).flip
    have : Flat l := MorphismProperty.of_isPullback (P := @Flat) sq.flip hf
    infer_instance

lemma Extends.diff {r : Sp A ⟶ Sp R} {u : Sp A ⟶ E.scheme.X}
    {v : Sp A ⟶ F.scheme.X} {φ : (E.map ι).Hom (F.map ι)}
    (h : Extends φ u v) (hu : u ≫ E.scheme.π = r)
    {p g} (hp : Difference r u p) (hg : Difference r v g) :
    Extends φ p g := by
  refine ⟨hg.base.trans hp.base.symm, ?_⟩
  intro T _ z i P hP
  obtain ⟨B, hB⟩ := E.lift_surj (i.comp ι) (u.pt ((pullback.fst r r).pt z)) (by
    rw [← Scheme.pt.pt_comp, hu, ← Scheme.pt.pt_comp, ← hp.base,
      Scheme.pt.pt_comp, hP, π_lift])
  obtain ⟨C, hC⟩ := E.lift_surj (i.comp ι) (u.pt ((pullback.snd r r).pt z)) (by
    rw [← Scheme.pt.pt_comp, hu, ← Scheme.pt.pt_comp, ← pullback.condition, ← hp.base,
      Scheme.pt.pt_comp, hP, π_lift])
  obtain rfl := E.lift_injective _ (hP.symm.trans (hp.sub z _ _ _ hB.symm hC.symm))
  erw [map_sub]
  exact hg.sub z _ _ _ (h.generic _ i _ hB.symm) (h.generic _ i _ hC.symm)

end differences

section cover
open IsLocalRing
variable [IsLocalRing R] {T : Type} [Field T]
lemma bc_generic_specializes {y : E.scheme.X} (hy : E.scheme.π y = closedPoint R)
    (j : R →+* T) :
    E.bc j (E.map j).generic ⤳ y := by
  rw [specializes_iff_forall_open]
  intro U hU hyU
  obtain ⟨x, hx, e⟩ := (specializes_closedPoint (Sp.map j (closedPoint T))).mem_open
    (E.scheme.π.isOpenMap U hU) ⟨y, hyU, hy⟩
  obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (E.pullback j) _ _ e
  exact ((Scheme.le_iff_specializes.mp ((E.map j).le_generic z)).map
    (E.bc j).continuous).mem_open hU hx

lemma lift_ptOs {X : Scheme.{0}} {x : X} (t : X.pt T) (hs : t.support ⤳ x) :
    ∃ z, (X.ptOs x).hom.pt z = t := by
  refine ⟨⟨Sp.map t.evalOs ≫ Spec.map (X.presheaf.stalkSpecializes hs)⟩, Scheme.pt.ext ?_⟩
  exact (Category.assoc ..).trans
    ((Sp.map t.evalOs ≫= Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs).trans
      (congrArg Scheme.pt.hom t.ptOs_map_evalOs))

lemma translate_generic {B : EC T} (P : B.Pt) :
    (translate P).hom B.generic = B.generic := by
  obtain ⟨z, hz⟩ := (translate P).hom.surjective B.generic
  have h := (Scheme.le_iff_specializes.mp (B.le_generic z)).map (translate P).hom.continuous
  rw [hz] at h
  exact (h.antisymm (Scheme.le_iff_specializes.mp (B.le_generic _))).eq

lemma surjective {y : E.scheme.X} (hy : E.scheme.π y = closedPoint R)
    {r : Sp (E.scheme.X.Os y) ⟶ Sp R}
    (hr : (E.scheme.X.ptOs y).hom ≫ E.scheme.π = r)
    {p} (hp : Difference r (E.scheme.X.ptOs y).hom p) :
    Surjective p := by
  constructor
  intro x
  obtain ⟨j, P, hP⟩ := E.exists_lift (E.scheme.X.ptRes x)
  let B := E.map j
  obtain ⟨k, Q, hQ⟩ := B.exists_lift (B.scheme.X.ptRes B.generic)
  have hg := bc_generic_specializes hy j
  obtain ⟨a, ha⟩ := lift_ptOs (E.lift (k.comp j) Q)
    (x := y) (by rw [← E.bc_lift, hQ, Scheme.pt.support_pt, Scheme.pt.support_ptRes]; exact hg)
  obtain ⟨b, hb⟩ := lift_ptOs (E.lift (k.comp j) (mapOn (translate P) k Q))
    (x := y) (by
      rw [← E.bc_lift, lift_mapOn, hQ, Scheme.pt.support_pt, Scheme.pt.support_pt,
        Scheme.pt.support_ptRes, translate_generic]
      exact hg)
  have ha' : r.pt a = Sp.pt (k.comp j) := by
    rw [← hr, Scheme.pt.pt_comp]
    exact (congrArg (E.scheme.π.pt) ha).trans (E.π_lift (k.comp j) Q)
  have hb' : r.pt b = Sp.pt (k.comp j) := by
    rw [← hr, Scheme.pt.pt_comp]
    exact (congrArg (E.scheme.π.pt) hb).trans (E.π_lift (k.comp j) (mapOn (translate P) k Q))
  have e : r.pt b = r.pt a := hb'.trans ha'.symm
  let z := (IsPullback.of_hasPullback r r).ptLift b a e
  have hz := hp.sub z (k.comp j) _ _
    ((congrArg _ ((IsPullback.of_hasPullback r r).ptLift_fst b a e)).trans hb)
    ((congrArg _ ((IsPullback.of_hasPullback r r).ptLift_snd b a e)).trans ha)
  exact ⟨z.support, by
    erw [← Scheme.pt.support_pt, hz, mapOn_translate, add_sub_cancel_left,
      ← map_lift, hP, Scheme.pt.support_map, Scheme.pt.support_ptRes]⟩

end cover

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R]

abbrev r (y : E.scheme.X) := (E.scheme.π.pt (E.scheme.X.ptOs y)).toRingHom
lemma vertical_r {y : E.scheme.X} (hy : E.scheme.π y = closedPoint R) :
    IsLocalHom (r y) := by
  have h := Sp.support_asIdeal (E.scheme.π.pt (E.scheme.X.ptOs y))
  rw [Scheme.pt.support_pt, Scheme.pt.support_ptOs, hy] at h
  change maximalIdeal R = (maximalIdeal _).comap (r y) at h
  exact ⟨fun a ha => by
    by_contra hn
    exact (show r y a ∈ maximalIdeal _ from h.le hn) ha⟩

lemma coheight_le {y : E.scheme.X} (hy : E.scheme.π y = closedPoint R) :
    Order.coheight y ≤ 1 + 1 := by
  have h := E.scheme.π.smoothAt y
  have := vertical_r hy
  have eq := h.formal_affine.relative_dimension h.fpAt.essFiniteType_affine
  rw [h.rdim_affine, E.rdim, Nat.cast_one, Scheme.height_maximalIdeal_os] at eq
  refine le_self_add.trans (eq.ge.trans (add_le_add_left ?_ _))
  rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim]
  simpa using Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R)

lemma exists_vertical (E : EC R) :
    ∃ y, E.scheme.π y = closedPoint R ∧
      IsDomain (E.scheme.X.Os y) ∧ IsPrincipalIdealRing (E.scheme.X.Os y) := by
  let B := E.map (residue R)
  let j := E.bc (residue R)
  have v (z : B.scheme.X) : E.scheme.π (j z) = closedPoint R := by
    rw [← Scheme.Hom.comp_apply, E.bc_π, Scheme.Hom.comp_apply,
      Subsingleton.elim (B.scheme.π z) (closedPoint (ResidueField R))]
    exact PrimeSpectrum.ext (maximalIdeal_comap (residue R))
  have : ¬ IsMin B.generic := by rw [← Order.height_eq_zero, B.height_generic]; simp
  obtain ⟨z, hz, nz⟩ := not_isMin_iff.mp this
  have : IsClosedImmersion j := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (E.pullback _).flip (IsClosedImmersion.spec_of_surjective _ residue_surjective)
  have lt : j z < j B.generic :=
    lt_of_le_not_ge (hz.map j.continuous)
      (fun e => nz (j.isClosedEmbedding.isInducing.specializes_iff.mp e))
  have := vertical_r (v B.generic)
  have h := E.scheme.π.smoothAt (j B.generic)
  have := h.formal_affine.regular h.fpAt.essFiniteType_affine
  exact ⟨_, v B.generic, IsRegularLocalRing.isDomain _, Scheme.isPrincipalIdealRing_os_of_regular
    ((ENat.add_le_add_iff_right (k := 1) (by simp)).mp
      ((Order.coheight_add_one_le lt).trans (coheight_le (v z))))⟩

variable [IsFractionRing R K]

lemma factor_fraction {A T : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsPrincipalIdealRing A] [CommRing T] {a : R →+* A} [IsLocalHom a]
    (L : Type) [Field L] [Algebra A L] [IsFractionRing A L]
    (z : A →+* T) (i : K →+* T) (e : z.comp a = i.comp ι) :
    ∃ f : L →+* T, f.comp (algebraMap A _) = z := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hu : IsUnit (z (a w)) := by
    rw [← RingHom.comp_apply, e]
    exact (isUnit_iff_ne_zero.mpr ((IsFractionRing.injective R K).ne hw.ne_zero
      |>.trans_eq (map_zero _))).map i
  have h (x : nonZeroDivisors A) : IsUnit (z x) := by
    by_contra hx
    obtain ⟨m, hm, hz⟩ := exists_max_ideal_of_mem_nonunits hx
    have ne : m.comap z ≠ ⊥ := fun h =>
      nonZeroDivisors.ne_zero x.property (h.le hz)
    have := (inferInstance : (m.comap z).IsPrime).isMaximal ne
    exact hm.ne_top (m.eq_top_of_isUnit_mem (show a w ∈ m.comap z by
      rw [eq_maximalIdeal this]
      exact fun h => hw.not_isUnit (isUnit_of_map_unit _ _ h)) hu)
  exact ⟨IsLocalization.lift h, RingHom.ext fun _ => IsLocalization.lift_eq ..⟩

lemma extend_local {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    (L : Type) [Field L] [Algebra A L] [IsFractionRing A L]
    [IsPrincipalIdealRing A] (φ : (E.map ι).Hom (F.map ι))
    (u : Sp A ⟶ E.scheme.X) [Flat u]
    (a : R →+* A) [IsLocalHom a] (ha : u ≫ E.scheme.π = Sp.map a) :
    ∃ v, Extends φ u v := by
  have inj : Function.Injective a := by
    have hf : a.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).mp
      (show Flat (Sp.map a) by rw [← ha]; infer_instance)
    let := a.toAlgebra
    have : Module.Flat R A := hf
    have : IsLocalHom (algebraMap R A) := (inferInstance : IsLocalHom a)
    have : Module.FaithfullyFlat R A := Module.FaithfullyFlat.of_flat_of_isLocalHom ..
    exact FaithfulSMul.algebraMap_injective R A
  let l := algebraMap A L
  have inj' : Function.Injective (l.comp a) := (IsFractionRing.injective _ _).comp inj
  obtain ⟨k, hk⟩ : ∃ k, l.comp a = RingHom.comp k ι :=
    ⟨IsFractionRing.lift inj', (RingHom.ext (IsFractionRing.lift_algebraMap inj')).symm⟩
  obtain ⟨B, hB⟩ := E.lift_surj (k.comp ι) (u.pt (Sp.pt l)) (by
    rw [← Scheme.pt.pt_comp, ha, ← hk]
    exact Scheme.pt.ext (Sp.map_comp ..).symm)
  let C := F.lift (k.comp ι) (φ.act k B)
  let s : ValuativeCommSq F.scheme.π :=
    { R := A
      K := L
      i₁ := C.hom
      i₂ := Sp.map a
      commSq := ⟨(congrArg Scheme.pt.hom (F.π_lift ..)).trans
        (show Sp.map (k.comp ι) = _ by rw [← hk, Sp.map_comp]; rfl)⟩ }
  have hp : IsProper F.scheme.π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  obtain ⟨m⟩ := hp.1.1.1 s
  obtain ⟨v, hC, hv⟩ : ∃ v, v.pt (Sp.pt l) = C ∧ v ≫ F.scheme.π = Sp.map a :=
    ⟨m.default.l, Scheme.pt.ext m.default.fac_left, m.default.fac_right⟩
  refine ⟨v, hv.trans ha.symm, ?_⟩
  intro T _ x i P hP
  obtain ⟨z, rfl⟩ : ∃ z, Sp.pt z = x := ⟨_, Sp.pt_toRingHom _⟩
  have e : z.comp a = i.comp ι := Sp.ptEquiv.symm.injective
    (show Sp.pt _ = Sp.pt (i.comp ι) by
      rw [← E.π_lift _ P, ← hP, ← Scheme.pt.pt_comp, ha]
      exact Scheme.pt.ext (Sp.map_comp ..))
  obtain ⟨f, rfl⟩ := factor_fraction L z i e
  obtain rfl : f.comp k = i := IsLocalization.ringHom_ext (nonZeroDivisors R)
    (by rw [← e, RingHom.comp_assoc, RingHom.comp_assoc, ← hk])
  have ez : Sp.pt (f.comp (algebraMap _ _)) = (Sp.pt l).map f := Scheme.pt.ext (Sp.map_comp ..)
  rw [ez, Scheme.pt.pt_map, ← hB, E.map_lift] at hP
  obtain rfl : P = B.map f := E.lift_injective _ hP.symm
  rw [ez, Scheme.pt.pt_map, hC]
  erw [φ.act_map]
  exact F.map_lift ..

lemma extend_dvr (E F : EC R) :
    Function.Surjective (fun f : E.Hom F => f.map ι) := by
  intro φ
  obtain ⟨y, hy, _, _⟩ := exists_vertical E
  have := vertical_r hy
  let u := (E.scheme.X.ptOs y).hom
  obtain ⟨v, h⟩ := extend_local (FractionRing (E.scheme.X.Os y)) φ u (r y)
    (congrArg Scheme.pt.hom (Sp.pt_toRingHom _).symm)
  obtain ⟨p, hp, flat⟩ := difference (show u ≫ E.scheme.π = _ from rfl)
  obtain ⟨g, hg, -⟩ := difference h.base
  have := flat inferInstance
  have := surjective hy rfl hp
  have : QuasiCompact p := by infer_instance
  exact descend (h.diff rfl hp hg)

end LiftDVR

public theorem LiftTheory.assemblyStep : LiftTheory where
  extend_dvr := LiftDVR.extend_dvr
  lift_nil := LiftProof.lift_nil
  divisible_nil := LiftProof.divisible_nil
  iso_of_torsion := LiftProof.iso_of_torsion

end OAI.NumberTheory.Transcendence.Modularity.EC
