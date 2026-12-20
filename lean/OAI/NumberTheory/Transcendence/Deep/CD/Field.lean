module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
import OAI.NumberTheory.Transcendence.Geo.Topos.AbPairing
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.Topos.ScalarPairing
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Étale cohomological dimension over fields

First calculation: rational coefficients and structure-module coefficients.
Indeed pick a finite Galois chart killing a class and average a
local witness. With structure-module coefficients, use a weighted
average formed with an element of trace one. Then for mod p
coefficients over a characteristic p field use the Artin–Schreier
sequence, tensoring by the coefficient sheaf.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.CD
open CategoryTheory AlgebraicGeometry
open EtSite

variable {K L : Type} [Field K] [Field L]
section
variable [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

public lemma sp_etale : Etale (Sp.map (algebraMap K L)) := by
  refine (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_
  rw [show CommRingCat.Hom.hom _ = algebraMap K L from rfl, RingHom.etale_algebraMap]
  exact ⟨.of_isSeparable .., Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

lemma chart_affine {A : Type} [CommRing A] (f : Sp A ⟶ Sp K) [Etale f] (x : Sp A) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ ∃ i : Sp L ⟶ Sp A, Mono i ∧
      x ∈ Set.range i ∧ i ≫ f = Sp.map (algebraMap K L) := by
  let := (Sp.pre f).toAlgebra
  have e : Sp.map (algebraMap K A) = f := Sp.map_pre _
  have : Algebra.Etale K A := (RingHom.etale_algebraMap ..).mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (show Etale (Sp.map _) from e.symm ▸ inferInstanceAs (Etale f)))
  let p := x.asIdeal
  have := Algebra.FormallyUnramified.finite_of_free K A
  have := IsArtinianRing.of_finite K A
  have : p.IsPrime := x.isPrime
  let := Ideal.Quotient.field p
  let i := Sp.map (Ideal.Quotient.mk p)
  have : IsClosedImmersion i :=
    .spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨A ⧸ p, inferInstance, inferInstance, inferInstance, inferInstance, i,
    inferInstance, ?_, ?_⟩
  · exact ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext (Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem)⟩
  · rw [← e, ← Sp.map_comp]
    rfl

/-- Étale charts over fields can be covered by monomorphic field charts. -/
public lemma chart {X : Scheme} (f : X ⟶ Sp K) [Etale f] (x : X) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ ∃ i : Sp L ⟶ X, Mono i ∧
      x ∈ Set.range i ∧ i ≫ f = Sp.map (algebraMap K L) := by
  obtain ⟨a,y,rfl⟩ := X.affineCover.exists_eq x
  have : Etale (X.affineCover.f a ≫ f) := inferInstance
  obtain ⟨L,_,_,_,_,i,_,⟨z,rfl⟩,e⟩ := @chart_affine _ _ _ _ _ this y
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, i ≫ X.affineCover.f a, ?_,
    ⟨z,rfl⟩, (Category.assoc ..).trans e⟩
  exact @mono_comp _ _ _ _ _ i _ _ (inferInstanceAs (Mono (X.affineCover.f a)))

def chartL (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : (EtSite (Sp K)).Obj :=
  ⟨_, Sp.map (algebraMap K L), sp_etale⟩

lemma galois_chart (U : (EtSite (Sp K)).Obj) (x : U.left) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : IsGalois K L), Nonempty (chartL K L ⟶ U) := by
  obtain ⟨E,_,_,_,_,i,_,_,e⟩ := chart U.hom x
  let L := IntermediateField.normalClosure K E (SeparableClosure K)
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K _ (SeparableClosure K)
  have : IsGalois K L := ⟨⟩
  let σ : E →ₐ[K] L :=
    (normalClosure.algHomEquiv ..).symm IsSepClosed.lift
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨Sp.map σ.toRingHom ≫ i,?_⟩⟩
  erw [Category.assoc, e]
  exact (Sp.map_comp σ.toRingHom (algebraMap K E)).symm.trans
    (congrArg Sp.map (RingHom.ext σ.commutes))

end

open CxSh

lemma local_bdry {A : AbSh (EtSite (Sp K))} {i : ℤ} (hi : 0 < i)
    {x : (A.single 0).Rsections.E i} (hx : (A.single 0).Rsections.Cycle x) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (_ : IsGalois K L), ((A.single 0).cochains ((EtSite (Sp K)).yon (chartL K L))).Bdry
      (((A.single 0).god.res (Sh.toUnit _)).f i x) := by
  let p := Scheme.GeomPt.of (Sp.map (algebraMap K (AlgebraicClosure K)))
  have : Subsingleton (((A.single 0).stalk p).E i) :=
    Cx.single.subsingleton hi.ne'
  have h : Subsingleton (((A.single 0).god.stalk p).H i) :=
    ((A.single 0).augment_qiso (AbSh.single.boundedBelow A 0) p i).2.subsingleton
  obtain ⟨U,⟨u⟩⟩ := (EtSite (Sp K)).inhabited p
  obtain ⟨V,v,j,_,hv⟩ := ((A.single 0).god.chartGerm p).bdry u
    (Cx.exact_iff.mp h _
      ((hx.map ((A.single 0).god.res (Sh.toUnit _))).map _))
  obtain ⟨L,_,_,_,_,l⟩ := galois_chart V v.up.center
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,
    hv.map ((A.single 0).god.presheaf.map l.some.op)⟩

namespace Trace

attribute [local implicit_reducible] chartL Sh.const
open OverPoint

section
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

abbrev W (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :=
  (EtSite (Sp K)).yon (chartL K L)

def mv (g : Gal(L/K)) : chartL K L ⟶ chartL K L :=
  ⟨Sp.map g.toRingEquiv.toRingHom,
    (Sp.map_comp ..).symm.trans (congrArg Sp.map (RingHom.ext g.commutes))⟩

def act (g : Gal(L/K)) := (EtSite (Sp K)).yonMap (mv g)

lemma ne (p : (Sp K).GeomPt) : Nonempty (W K L p) :=
  (nonempty_lift_iff p (chartL K L).hom).mpr ⟨(Classical.ofNonempty : Sp L),Subsingleton.elim ..⟩

lemma transitive {p : (Sp K).GeomPt} (u v : W K L p) :
    ∃ g : Gal(L/K), (act g).app p u = v := by
  let := (Sp.pre p.hom).toAlgebra
  let := (Sp.pre u.hom).toAlgebra
  have e (w : W K L p) : (Sp.pre w.hom).comp (algebraMap K L) = Sp.pre p.hom :=
    Function.LeftInverse.injective Sp.pre_map
      ((Sp.map_comp ..).trans (by rw [Sp.map_pre, Sp.map_pre]; exact w.fac))
  let : IsScalarTower K L p.Ω := .of_algebraMap_eq' (e u).symm
  let s : L →ₐ[K] p.Ω := ⟨Sp.pre v.hom, DFunLike.congr_fun (e v)⟩
  obtain ⟨g,h⟩ := (Normal.algHomEquivAut K p.Ω L).symm.surjective s
  refine ⟨g,Lift.ext ?_⟩
  have e : (Sp.pre u.hom).comp g.toRingEquiv.toRingHom = Sp.pre v.hom :=
    congrArg AlgHom.toRingHom h
  rw [← Sp.map_pre v.hom, ← e, Sp.map_comp, Sp.map_pre]
  rfl

lemma descends {B : CxSh (EtSite (Sp K))} {i : ℤ}
    (y : (B.sectionCx (W K L)).E i) (h : ∀ g, (B.res (act g)).f i y = y) :
    ∃ x, (B.res (Sh.toUnit _)).f i x = y := by
  have e (p) (u : W K L p) : y.app p (ne p).some = y.app p u := by
    obtain ⟨g,hg⟩ := transitive u (ne p).some
    rw [← hg]
    exact congrArg (fun z => z.app p u) (h g)
  refine ⟨⟨fun p _ => y.app p (ne p).some, ?_⟩, section_ext e⟩
  refine Sheets.Map.of_surjective ((W K L).toUnit.map) (fun p _ => ⟨(ne p).some,rfl⟩) ?_
  rw [funext fun p => funext (e p)]
  exact y.map

lemma sum_bdry {B : CxSh (EtSite (Sp K))} {i : ℤ}
    {x : (B.sectionCx (Sh.const _ Unit)).E i}
    {y : (B.sectionCx (W K L)).E i} (hy : (B.sectionCx _).Bdry y)
    (h : ∑ g : Gal(L/K), (B.res (act g)).f i y = (B.res (Sh.toUnit _)).f i x) :
    (B.sectionCx _).Bdry x := by
  obtain ⟨t,rfl⟩ := hy
  obtain ⟨z,hz⟩ := descends (∑ g : Gal(L/K), (B.res (act g)).f _ t) (by
    intro a
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
    have e : Sheets.Hom.comp (act b) (act a) = act (a*b) := by
      refine Sheets.Hom.ext (funext fun p => funext fun u => Lift.ext ?_)
      exact (Category.assoc ..).trans
        (congrArg (u.hom ≫ ·) (Sp.map_comp ..).symm)
    change ((B.res (act a)).comp (B.res (act b))).f _ t = _
    rw [← B.res_comp, e]; rfl)
  refine ⟨z, ?_⟩
  have inj : Function.Injective ((B.res (W K L).toUnit).f i) :=
    fun _ _ h => section_ext fun p _ =>
      congrArg (fun z => z.app p (ne p).some) h
  apply inj
  rw [← Cx.Hom.comm, hz, map_sum, ← h]
  simp only [Cx.Hom.comm]

end

public lemma rational (A : AbSh (EtSite (Sp K)))
    (h : ∀ p (n : ℕ), n ≠ 0 → Function.Bijective (fun x : A.stalk p => n • x)) :
    A.Acyclic := by
  intro i hi
  apply Cx.exact_iff.mpr
  intro x hx
  obtain ⟨L,_,_,_,_,hy⟩ := local_bdry hi hx
  let n := Fintype.card Gal(L/K)
  let f := n • (AbSh.Hom.id A)
  apply (Cx.cl_eq_zero hx).mp
  apply (f.bijective_H (fun p => by
    rw [show f = _ from rfl, AbSh.Hom.nsmul_app, Pi.smul_apply]
    convert h p n Fintype.card_pos.ne' using 1
    exact funext fun x => AddMonoidHom.smul_apply ..) i).1
  rw [map_zero]
  change ((f.single 0).rg.H i) _ = _
  rw [Cx.Hom.H_cl _ hx]
  apply (Cx.cl_eq_zero (hx.map _)).mpr
  have e : (f.single 0).rg = n • Cx.Hom.id _ := by
    change CxSh.Hom.rgAdd (AbSh.Hom.singleAdd 0 (_ • _)) = _
    rw [map_nsmul, map_nsmul]
    change n • (((AbSh.Hom.id A).single 0).rg) = _
    rw [AbSh.Hom.single_id, CxSh.Hom.rg_id]
  rw [e, Cx.Hom.nsmul_f, AddMonoidHom.smul_apply]
  refine sum_bdry hy ?_
  rw [map_nsmul]
  change _ = Fintype.card Gal(L/K) • _
  rw [← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ _ => rfl

def action {S : Site} {R : RingSh S} (A : ModSh R) :
    AbSh.Pairing R.toAbSh A.toAbSh A.toAbSh :=
  ⟨fun p =>
    (show R p →+ A p →+ A p from
      ⟨⟨DistribSMul.toAddMonoidHom _, AddMonoidHom.ext (zero_smul _)⟩,
        fun _ _ => AddMonoidHom.ext (add_smul _ _)⟩),
    fun _ _ _ => A.good_smul⟩

variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

def scalar (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    L →+ ((((EtO (Sp K)).toAbSh.single 0).sectionCx (W K L)).E 0) :=
  ((AbSh.single.mk 0 ((EtO (Sp K)).toAbSh)).onSection _).comp
    (((EtO.secEquiv (chartL K L)).toAddMonoidHom).comp Sp.global.toAddMonoidHom)

lemma scalar_act (g : Gal(L/K)) (x : L) :
    ((((EtO (Sp K)).toAbSh.single 0).res (act g)).f 0)
      (scalar K L x) = scalar K L (g x) := by
  refine congrArg
    ((AbSh.single.mk 0 ((EtO (Sp K)).toAbSh)).onSection (W K L))
    ((EtO.secEquiv_res (mv g) (Sp.global x)).trans ?_)
  exact congrArg (EtO.secEquiv (chartL K L))
    (Sp.appTop_map_global g.toRingEquiv.toRingHom x)

lemma acts_one (A : ModSh (EtO (Sp K))) :
    (action A).singleZero.ActsLeft (scalar K L 1) (.id _) := by
  intro p u j y
  by_cases h : j = 0
  · subst j
    exact Cx.single.ext (show u.germ (Sp.global 1) • Cx.single.val y = _ from
      by rw [map_one, map_one, one_smul]; rfl)
  exact (Cx.single.subsingleton h).allEq ..

public lemma mod_acyclic (A : ModSh (EtO (Sp K))) : A.toAbSh.Acyclic := by
  intro i hi
  apply Cx.exact_iff.mpr
  intro x hx
  obtain ⟨L,_,_,_,_,hy⟩ := local_bdry hi hx
  obtain ⟨a,ha⟩ := Algebra.trace_surjective K L 1
  have ea : ∑ g : Gal(L/K), g a = 1 := by
    rw [← trace_eq_sum_automorphisms, ha, map_one]
  let y := ((A.toAbSh.single 0).god.res (W K L).toUnit).f i x
  let j := ((EtO (Sp K)).toAbSh.single 0).intoCochains (W K L)
  let P := (action A).singleZero
  let p := P.onCochains (W K L)
  refine sum_bdry (p.bdry_right (zero_add i)
    ((AbSh.cycle_single_section _ _ _ (scalar K L a)).map j) hy) ?_
  let t := ((p.f (zero_add i)).flip y).comp ((j.f 0).comp (scalar K L))
  refine Eq.trans (b := ∑ g : Gal(L/K), t (g a)) (Finset.sum_congr rfl fun g _ => ?_) ?_
  · refine (P.god.maps_res (act g) (zero_add i) _ _).trans ?_
    refine congrArg ((p.f (zero_add i)).flip y) ?_
    exact (Cx.Hom.congr_f (intoCochains_res _ (act g)) _).trans
      (congrArg (j.f 0) (scalar_act g a))
  · rw [← map_sum, ea]
    refine ((acts_one (L := L) A).onCochains y).trans ?_
    rw [Hom.onCochains_id]; rfl

end Trace

namespace AS

open Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime]

section
variable {R : Type*} [CommRing R] [StrictHenselian R] [CharP R p]

lemma surj (a : R) : ∃ x, x ^ p - x = a := by
  let f := X ^ p - (X + C a)
  have df : derivative f = -1 := by simp [f,derivative_X_pow, CharP.cast_eq_zero]
  have hpm : 1 < p := (Fact.out : p.Prime).one_lt
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hpm)
  have ds : derivative (f.map (residue R)) = -1 := by rw [derivative_map, df]; simp
  obtain ⟨t,ht⟩ := IsSepClosed.exists_root (f.map (residue R)) (by
    intro e; rw [eq_C_of_degree_le_zero e.le] at ds; simp at ds)
    (by refine ⟨0,-1,?_⟩; rw [ds]; simp)
  rw [IsRoot, eval_map] at ht
  obtain ⟨x,hx,_⟩ := ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp inferInstance f hm t ht
    (by rw [df]; simp)
  simp [f, IsRoot] at hx
  exact ⟨x,by rw [sub_eq_zero.mp hx]; abel⟩

lemma ker (ι : ZMod p →+* R) {x : R} (hx : x ^ p = x) : ∃ a, ι a = x := by
  let h := (residue R).comp ι
  have : CharP (ResidueField R) p :=
    CharP.of_ringHom_of_ne_zero h p (Fact.out : p.Prime).ne_zero
  obtain ⟨a,ha⟩ := (show (⊥ : Subfield (ResidueField R)) ≤ h.fieldRange from bot_le)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr (show (residue R x) ^ p = residue R x from by
      rw [← map_pow, hx]))
  let y := ι a - x
  have hy : residue R y = 0 := (map_sub ..).trans (sub_eq_zero.mpr ha)
  have hu : IsUnit (1 - y^(p-1)) :=
    .of_map (residue R) _ (by
      rw [map_sub,map_one,map_pow,hy,zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt),sub_zero]
      exact isUnit_one)
  refine ⟨a,sub_eq_zero.mp (hu.mul_left_cancel ?_)⟩
  rw [mul_zero,sub_mul,one_mul, show (ι a - x) = y from rfl,
    ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
  dsimp only [y]
  rw [sub_pow_char, hx, ← map_pow, ZMod.pow_card,sub_self]
end

def asMod {S : Site} (A : AbSh S) (h : ∀ x (a : A.stalk x), p • a = 0) :
    ModSh (RingSh.const S (ZMod p)) where
  stalk x := A.stalk x
  instModule x := AddCommGroup.zmodModule (h x)
  sheets := A.sheets
  good_zero := A.sheets.good_zero _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := by
    let (x : S.pt) := AddCommGroup.zmodModule (h x)
    suffices (Sheets.const S (ZMod p)).Map₂ A.sheets A.sheets (fun _ => (· • ·)) from
      fun _ _ _ h => this h
    refine Sheets.map₂_from_const fun x => ?_
    rw [← x.natCast_zmod_val]
    simpa only [Nat.cast_smul_eq_nsmul] using
      (show A.sheets.Map A.sheets (fun _ y => x.val • y) from
        fun _ _ hs => hs.nsmul x.val)

variable [CharP K p]

local instance stalk_char (x : (EtSite (Sp K)).pt) : CharP ((EtO (Sp K)) x) p :=
  CharP.of_ringHom_of_ne_zero ((OverPoint.germ x).comp Sp.global.toRingHom)
    p (Fact.out : p.Prime).ne_zero

variable (K p) in
def baseMap : RingSh.Map (Geom.id _) (RingSh.const _ (ZMod p)) (EtO (Sp K)) where
  stalk x := ZMod.castHom dvd_rfl _
  good := by
    rw [Geom.pull_id]
    refine Sheets.map_from_const fun x => ?_
    rw [← x.natCast_zmod_val]
    simp only [map_natCast]
    intro U; exact Sheets.good_natCast _ U x.val

variable (K p) in
def frob : RingSh.Map (Geom.id _) (EtO (Sp K)) (EtO (Sp K)) where
  stalk x := frobenius _ p
  good := by
    rw [Geom.pull_id]
    change (EtO (Sp K)).sheets.Map (EtO (Sp K)).sheets _
    exact fun _ _ hs => hs.pow p

lemma exact_linear {R : Type*} [CommRing R] [StrictHenselian R] [CharP R p]
    {M N : Type*} [AddCommGroup M] [Module (ZMod p) M]
    [AddCommGroup N] [Module R N]
    {ι : ZMod p →+* R} (u : M →ₛₗ[ι] N) (F : N →ₛₗ[frobenius R p] N)
    (hu : IsBC ι u) (hF : ∀ x, F (u x) = u x) :
    Function.Injective u ∧ Function.Exact u (fun x => F x - x) ∧
      Function.Surjective (fun x => F x - x) := by
  let b := Module.Free.chooseBasis (ZMod p) M
  let c := hu.basis b
  have e (i) : c i = u (b i) := hu.basis_apply ..
  have sb (x) : ∑ i ∈ (b.repr x).support, b.repr x i • b i = x := b.linearCombination_repr x
  have sc (x) : ∑ i ∈ (c.repr x).support, c.repr x i • c i = x := c.linearCombination_repr x
  have su (x) : ∑ i ∈ (b.repr x).support, ι (b.repr x i) • c i = u x := by
    simp_rw [e,← u.map_smulₛₗ]
    rw [← map_sum]
    exact congrArg u (sb _)
  have sF (x) : ∑ i ∈ (c.repr x).support, (c.repr x i) ^ p • c i = F x := by
    refine Eq.trans ?_ (congrArg F (sc x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [F.map_smulₛₗ,e,hF]; rfl
  refine ⟨(injective_iff_map_eq_zero u).mpr ?_, ?_, ?_⟩
  · intro x hx
    have := linearIndependent_iff'.mp c.linearIndependent _ _ ((su x).trans hx)
    rw [← sb x]
    exact Finset.sum_eq_zero fun i hi => by rw [ι.injective (this i hi |>.trans (map_zero _).symm), zero_smul]
  · intro x
    rw [sub_eq_zero]
    refine ⟨fun hx => ?_, by rintro ⟨y,rfl⟩; exact hF y⟩
    have h (i) (hi : i ∈ (c.repr x).support) : ∃ a, ι a = c.repr x i := by
      refine ker _ (sub_eq_zero.mp (linearIndependent_iff'.mp c.linearIndependent _
        (fun j => c.repr x j ^ p - c.repr x j) ?_ i hi))
      simp_rw [sub_smul, Finset.sum_sub_distrib, sF, hx]
      exact sub_eq_zero.mpr (sc x).symm
    choose! a ha using h
    refine ⟨∑ i ∈ (c.repr x).support, a i • b i, ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (sc x)
    exact Finset.sum_congr rfl fun i hi => by rw [u.map_smulₛₗ, ha i hi, e]
  · intro x
    choose a ha using fun i => surj (p := p) (c.repr x i)
    refine ⟨∑ i ∈ (c.repr x).support, a i • c i, ?_⟩
    dsimp only
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ (sc x)
    exact Finset.sum_congr rfl fun i _ => by rw [F.map_smulₛₗ,e,hF, frobenius_def,← sub_smul,ha]

def unlin {S : Site} {R T : RingSh S} {φ : RingSh.Map (Geom.id S) R T}
    {M : ModSh R} {N : ModSh T} (u : ModSh.Map φ M N) :
    M.toAbSh.Hom N.toAbSh where
  app x := (u x).toAddMonoidHom
  map := by have h := u.good; rw [Geom.pull_id] at h; exact h

public theorem vanishing (A : AbSh (EtSite (Sp K))) (h : ∀ x (a : A.stalk x), p • a = 0)
    (i : ℤ) (hi : 1 < i) : Subsingleton (A.H i) := by
  let M := asMod A h
  let φ := baseMap K p
  let N := φ.pullMod M
  let u := φ.unitMod M
  have hu := φ.isBC_unitMod M
  let ψ := frob K p
  let w : ModSh.Map (ψ.comp φ) M N := {
    stalk x := {
      toFun := u x
      map_add' := map_add (u x)
      map_smul' := by
        intro a y
        change u x (a • y) = (ψ.comp φ) x a • u x y
        have e : (ψ.comp φ) x = φ x :=
          (Subsingleton.elim (α := ZMod p →+* _) ..)
        rw [e]
        exact (u x).map_smulₛₗ a y }
    good := by rw [Geom.pull_comp, Geom.pull_id]; exact u.good }
  let F := hu.liftMap ψ w
  let t := unlin F - .id _
  let inst (x) : Module (ZMod p) (M x) := M.instModule x
  have aux (x) : Function.Injective ((unlin u).app x) ∧
      Function.Exact ((unlin u).app x) (t.app x) ∧ Function.Surjective (t.app x) :=
    exact_linear (u x) (F x) (hu x) (hu.liftMap_apply (φ := ψ) w x)
  have ses : AbSh.ShortExact (unlin u) t :=
    ⟨fun x => (aux x).1, fun x => (aux x).2.1, fun x => (aux x).2.2⟩
  have hac := Trace.mod_acyclic N
  have : Subsingleton ((φ.pullMod M).toAbSh.H i) := hac _ (by omega)
  exact (Cx.inj_of_exact_zero (ses.les.left (sub_add_cancel i 1))
    (hac _ (by omega))).subsingleton

end AS

end OAI.NumberTheory.Transcendence.Deep.CD
