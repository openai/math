module

public import OAI.NumberTheory.Transcendence.Deep.Kummer.Extension
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import Mathlib.RingTheory.Etale.Field

import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Deep.Jet.Branch
import OAI.NumberTheory.Transcendence.Deep.Jet.Normal
import OAI.NumberTheory.Transcendence.Deep.Kummer.Local
import OAI.NumberTheory.Transcendence.Deep.Et.Integral

import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Jet invariance of H¹ of the generic fiber after finite base change

We prove invariance at each field branch using finite jet determinacy,
then descend by injectivity of pullback.
-/

namespace OAI.NumberTheory.Transcendence.Deep.Jet

open CategoryTheory Limits AlgebraicGeometry

section

variable {M : Type} [AddCommGroup M]

private lemma discrete_zero {X : Scheme.{0}}
    (U : X → X.Opens) (hu : ∀ x y, y ∈ U x ↔ y = x)
    {i : ℤ} (a : Et.cohom M X i)
    (ha : ∀ x, (Et.pull M (U x).ι).H i a = 0) : a = 0 := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj a
  rw [Cx.cl_eq_zero hz]
  let P := (Et.coeff M X).rgShape
  let f (x) := Et.pull M (U x).ι
  let r (x) : (Et.coeff M X).Arrow (Et.coeff M (U x)) :=
    CxSh.Arrow.const (EtSite.map (U x).ι) (.id _)
  have hr (x) : (r x).IsPull := fun _ _ => Function.bijective_id
  have mv (x) (q : (U x).toScheme.GeomPt) :
      P.Match (Et.coeff M (U x)).rgShape (f x) (q.push (U x).ι) q :=
    CxSh.Arrow.match_rg (t := r x) q ((hr x).dataMap_etale (U x).ι rfl q)
  have e : i - 1 + 1 = i := by omega
  have lift (x) : ∃ w,
      (Et.cochain M (U x)).d e ((f x).f (i-1) w) = (f x).f i z := by
    specialize ha x
    rw [Cx.Hom.H_cl _ hz, Cx.cl_eq_zero (hz.map _)] at ha
    obtain ⟨y,hy⟩ := ha
    obtain ⟨w,rfl⟩ := (hr x).rg_surjective_open (U x).ι rfl _ y
    exact ⟨w,hy⟩
  choose w hw using lift
  obtain ⟨y,hy⟩ := P.exists_ev fun (q : X.GeomPt) => P.ev q (i-1) (w q.center)
  have wt (x) : (f x).f (i-1) y = (f x).f _ (w x) := by
    apply (Et.coeff M (U x)).rgShape.ext_ev
    intro q
    rw [(mv x q).eq_iff, hy, OverPoint.center_push, (hu x ((U x).ι q.center)).mp q.center.prop]
  refine ⟨y, P.ext_ev (fun (p : X.GeomPt) => ?_)⟩
  let x := p.center
  obtain ⟨t⟩ := (p.nonempty_lift_open (U x)).mpr ((hu ..).mpr rfl)
  rw [← t.push_up, ← (mv x t.up).eq_iff, ← (f x).comm, wt, hw]

set_option backward.isDefEq.respectTransparency false in
private lemma zero_of_vanish_points {T : Type} [CommRing T] [_root_.IsReduced T]
    [DiscreteTopology (PrimeSpectrum T)] {i : ℤ} (a : Et.cohom M (Sp T) i)
    (h : ∀ p : PrimeSpectrum T,
      (Et.pull M (Sp.map (Ideal.Quotient.mk p.asIdeal))).H i a = 0) :
    a = 0 := by
  have : DiscreteTopology (Sp T) := inferInstanceAs (DiscreteTopology (PrimeSpectrum T))
  let U (p : Sp T) : (Sp T).Opens := ⟨{p}, isOpen_discrete _⟩
  refine discrete_zero U (fun _ _ => Iff.rfl) a ?_
  intro p
  let f := Sp.map (Ideal.Quotient.mk p.asIdeal)
  have range : p ∈ Set.range f := by
    refine ⟨⟨⊥, inferInstance⟩, PrimeSpectrum.ext ?_⟩
    exact Ideal.mk_ker
  have : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Surjective (pullback.fst (U p).ι f) := by
    constructor
    intro x
    change x ∈ Set.range _
    rw [Scheme.Pullback.range_fst]
    simpa only [Set.mem_preimage, show (U p).ι x = p from x.2]
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst (U p).ι f)
  have e : (U p).ι = (inv (pullback.fst (U p).ι f) ≫ pullback.snd _ _) ≫ f := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  rw [e, Et.pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, h p, map_zero]

end

private lemma tubes_etale {U V X Y : Scheme.{0}}
    {f : U ⟶ V} {j : U ⟶ X} {k : V ⟶ Y} {p : X ⟶ Y}
    [Etale p] (sq : IsPullback f j k p)
    (h : Et.ConnectedTubes k) : Et.ConnectedTubes j := by
  intro x
  let e := ((IsPullback.of_hasPullback j x.locMap).paste_horiz sq).isoPullback.trans
    (asIso (pullback.map k (x.locMap ≫ p) k (x.push p).locMap
      (𝟙 _) (x.mapLoc p) (𝟙 _) (by simp) (by simp)))
  have := h (x.push p)
  exact e.inv.surjective.connectedSpace e.inv.continuous

section

variable {n : ℕ} {B K : Type} [CommRing B] [Field K] [Algebra B K]

open IsLocalRing
open scoped nonZeroDivisors

local notation "ι" => algebraMap B K

private lemma horizontal_eq (z : KummerRoot n B) (u : Kˣ)
    (p : Ideal B) [p.IsPrime]
    (j : Localization.AtPrime p →+* K)
    (hj : ∀ b, j (algebraMap B _ b) = ι b)
    (a : Et.cohom (ZMod n) (Sp (Localization.AtPrime p)) 1)
    (ha : (Et.pull _ (Sp.map j)).H 1 a = (z.map ι).symbol u) :
    ∃ s ∉ p, ∃ t ∉ p, ∃ x : K, x ≠ 0 ∧ x ^ n * ι t = u.val * ι s := by
  let z' := z.map (algebraMap B (Localization.AtPrime p))
  have h : z'.map j = z.map ι := KummerRoot.ext (hj _)
  obtain ⟨v,rfl⟩ := z'.symbol_surjective_local a
  rw [KummerRoot.pull_symbol, h] at ha
  obtain ⟨x,hx⟩ := ((z.map ι).symbol_eq_zero _).mp
    (((z.map ι).symbol_div u _).trans (sub_eq_zero.mpr ha.symm))
  obtain ⟨s,hs,t,ht,eq⟩ := clear_unit v
  refine ⟨s,hs,t,ht,x,x.ne_zero,?_⟩
  have e := congrArg j eq
  rw [map_mul, hj, hj] at e
  have e' := congrArg Units.val (eq_div_iff_mul_eq'.mp hx)
  rw [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [← e, ← mul_assoc, ← e']
  rfl

variable [IsFractionRing B K]

private lemma integral_symbol (z : KummerRoot n K) (a : Et.cohom (ZMod n) (Sp K) 1) :
    ∃ (u : Kˣ) (f : B), z.symbol u = a ∧ u.val = ι f := by
  obtain ⟨u,rfl⟩ := z.symbol_surjective_local a
  obtain ⟨⟨b,d⟩,eq⟩ := IsLocalization.surj B⁰ u.val
  let t := (IsLocalization.map_units K d).unit
  refine ⟨u * t ^ n, b * d.1 ^ (n-1), ?_, ?_⟩
  · rw [KummerRoot.symbol_mul, (z.symbol_eq_zero _).mpr ⟨_,rfl⟩, add_zero]
  · rw [map_mul,map_pow,Units.val_mul, Units.val_pow_eq_pow_val]
    change _ = ι b * (t.val) ^ _
    rw [← show u.val * t.val = ι b from eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel z.pos]

private lemma local_stable
    [IsDomain B] [IsNoetherianRing B] [StrictHenselian B] [IsIntegrallyClosed B]
    (dim : ringKrullDim B ≤ 2)
    {q : B} (hq : q ≠ 0) (hn : IsUnit (n : B))
    (a : Et.cohom (ZMod n) (Sp K) 1)
    (extend : ∀ (p : Ideal B) [p.IsPrime], q ∉ p →
      ∃ j : Localization.AtPrime p →+* K, (∀ b, j (algebraMap B _ b) = ι b) ∧
        ∃ c, (Et.pull (ZMod n) (Sp.map j)).H 1 c = a) :
    ∃ N : ℕ, ∀ σ : K →+* K, σ (ι q) = ι q →
      (∀ x : B, ∃ y : B, y - x ∈ maximalIdeal B ^ N ∧ σ (ι x) = ι y) →
      (Et.pull _ (Sp.map σ)).H 1 a = a := by
  obtain ⟨z⟩ := KummerRoot.nonempty_of_strict hn
  obtain ⟨u,f,rfl,uf⟩ := integral_symbol (B := B) (z.map ι) a
  have hf : f ≠ 0 := fun h => u.ne_zero (by rw [uf,h,map_zero])
  obtain ⟨N,hN⟩ := finite_jet (K := K) dim z.pos hq hf fun p hp _ hqp => by
    obtain ⟨j,hj,c,hc⟩ := extend p hqp
    simpa only [uf] using horizontal_eq z u p j hj c hc
  refine ⟨N+1,fun σ hqσ jet => ?_⟩
  have root : (z.map ι).map σ = z.map ι := by
    apply KummerRoot.ext
    change σ (ι z.ζ) = ι z.ζ
    obtain ⟨y,hy,e⟩ := jet z.ζ
    rw [e]
    exact congrArg ι (KummerRoot.eq_of_pow_eq_of_map_eq (residue B) hn z.isUnit
      ((IsFractionRing.injective B K) (by
        rw [map_pow _ y, ← e, ← map_pow, ← map_pow, z.pow_eq_one, map_one, map_one]))
      (Ideal.Quotient.eq.mpr ((Ideal.pow_le_self (Nat.succ_ne_zero N)) hy)).symm).symm
  obtain ⟨c,v,hv,eq⟩ := hN σ hqσ fun x => by
    obtain ⟨y,hy,e⟩ := jet x
    exact ⟨y, Ideal.pow_le_pow_right (Nat.le_succ _) hy, e⟩
  have unit : IsUnit v := by
    refine notMem_maximalIdeal.mp fun h => ?_
    exact (maximalIdeal.isMaximal B).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa using (maximalIdeal B).sub_mem h hv))
  rw [KummerRoot.pull_symbol, root, ← sub_eq_zero,
    ← KummerRoot.symbol_div, KummerRoot.symbol_eq_zero]
  have nz : c ≠ 0 := fun e => (unit.map ι).ne_zero (by
    rw [← eq, e, zero_pow z.pos.ne', mul_zero])
  obtain ⟨w, hw⟩ := KummerRoot.pow_surjective hn unit.unit
  refine ⟨Units.map ι w / Units.mk0 _ nz, ?_⟩
  rw [div_pow, ← map_pow, hw, div_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
  rw [← uf] at eq
  exact eq.symm

end

open IsLocalRing
open scoped nonZeroDivisors TensorProduct

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
variable {q : A} {C : Set S} {n : ℕ}

private lemma branch_stable
    [IsDomain A] [IsNoetherianRing A] [StrictHenselian A] [IsIntegrallyClosed A]
    (dim : ringKrullDim A ≤ 2)
    {T : Type} [CommRing T] [DiscreteTopology (PrimeSpectrum T)]
    [Algebra A T] [Algebra S T] [IsScalarTower A S T]
    [IsLocalization (Algebra.algebraMapSubmonoid S A⁰) T]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    {K : Type} [Field K] [Algebra F K] [Algebra A K] [IsScalarTower A F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (π : T →ₐ[A] K) (surj : Function.Surjective π)
    (sp : Spanning q C)
    (hn : IsUnit (n : A)) (a : Et.cohom (ZMod n) (Sp S) 1) :
    ∃ N, ∀ m : Movement q C, PreservesJet m.base N →
      (Et.pull _ (Sp.map (π.toRingHom.comp (algebraMap S T)))).H 1
          ((Et.pull _ (Sp.map m.up)).H 1 a - a) = 0 := by
  let B := integralClosure A K
  have inj : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  have : Module.Finite A B := IsIntegralClosure.finite A F K B
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : StrictHenselian B := Hensel.strict_of_domain A
  have : IsLocalHom (algebraMap A B) := Hensel.localHom_of_integral A
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension F
  have : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension F K
  have dimB : ringKrullDim B ≤ ringKrullDim A :=
    Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) fun p p' h =>
      Ideal.IsIntegral.under_lt_under (show p.asIdeal < p'.asIdeal from h)
  have nq : algebraMap A B q ≠ 0 := fun e =>
    (map_ne_zero_iff _ inj).mpr sp.nz (congrArg Subtype.val e)
  let g := π.comp (IsScalarTower.toAlgHom A S T)
  obtain ⟨n',stable⟩ := local_stable (dimB.trans dim) nq
    (by simpa using hn.map (algebraMap A B))
    ((Et.pull _ (Sp.map g.toRingHom)).H 1 a)
    fun p _ hp => by
      obtain ⟨j,f,e,e'⟩ := sp.horizontal g p hp
      refine ⟨j,e,(Et.pull _ (Sp.map f)).H 1 a,?_⟩
      rw [Et.extPull_twice, ← Sp.map_comp, show j.comp f = g.toRingHom from RingHom.ext e']
  obtain ⟨N,lift⟩ := sp.branchLift π surj inj n'
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨ρ,e,jet⟩ := lift m hm
  change ∀ x, ρ (g x) = g (m.up x) at e
  have param : ρ (algebraMap A K q) = algebraMap A K q := by
    rw [← g.commutes, e, m.comm, m.param]
  have comp : ρ.comp g.toRingHom = g.toRingHom.comp m.up := RingHom.ext e
  change (Et.pull _ (Sp.map g.toRingHom)).H 1 _ = _
  rw [map_sub, sub_eq_zero, Et.extPull_twice, ← Sp.map_comp, ← comp, Sp.map_comp,
      ← Et.extPull_twice]
  exact stable ρ param jet

private lemma total_stable
    [IsDomain A] [IsNoetherianRing A] [StrictHenselian A] [IsIntegrallyClosed A]
    (dim : ringKrullDim A ≤ 2)
    (T F : Type) [CommRing T] [Algebra A T] [Algebra S T] [IsScalarTower A S T]
    [IsLocalization (Algebra.algebraMapSubmonoid S A⁰) T]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F T] [IsScalarTower A F T] [Algebra.Etale F T]
    (sp : Spanning q C)
    (hn : IsUnit (n : A)) (a : Et.cohom (ZMod n) (Sp S) 1) :
    ∃ N, ∀ m : Movement q C, PreservesJet m.base N →
      (Et.pull _ (Sp.map (algebraMap S T))).H 1
          ((Et.pull _ (Sp.map m.up)).H 1 a - a) = 0 := by
  have := Algebra.FormallyUnramified.finite_of_free F T
  have := Algebra.FormallyUnramified.isReduced_of_field F T
  have := IsArtinianRing.of_finite F T
  have pt (p : PrimeSpectrum T) :
      ∃ N, ∀ m : Movement q C, PreservesJet m.base N →
        (Et.pull _ (Sp.map ((Ideal.Quotient.mk p.asIdeal).comp (algebraMap S T)))).H 1
          ((Et.pull _ (Sp.map m.up)).H 1 a - a) = 0 := by
    have : p.asIdeal.IsMaximal := p.isPrime.isMaximal'
    let := Ideal.Quotient.field p.asIdeal
    have := Algebra.FormallyUnramified.isSeparable F (T ⧸ p.asIdeal)
    exact branch_stable dim F (Ideal.Quotient.mkₐ A p.asIdeal) Ideal.Quotient.mk_surjective
      sp hn a
  choose N hN using pt
  obtain ⟨k,hk⟩ := (Set.finite_range N).bddAbove
  refine ⟨k,fun m hm => zero_of_vanish_points _ fun p => ?_⟩
  rw [Et.extPull_twice, ← Sp.map_comp]
  exact hN p m (hm.mono (hk (Set.mem_range_self p)))

variable [IsRegularLocalRing A] [StrictHenselian A]

private lemma movement_stable [EtLocalBC.{0}]
    (dim : ringKrullDim A ≤ 2)
    [Algebra.Etale A S] (sp : Spanning q C)
    (hn : IsUnit (n : A)) (a : Et.cohom (ZMod n) (Sp S) 1) :
    ∃ N, ∀ m : Movement q C, PreservesJet m.base N →
      (Et.pull _ (Sp.map m.up)).H 1 a = a := by
  have := IsRegularLocalRing.isDomain A
  have := IsRegularLocalRing.uniqueFactorizationMonoid A
  have := IsRegularLocalRing.isRegularRing A
  have : Etale (Sp.map (algebraMap A S)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  let F := FractionRing A
  let T := F ⊗[A] S
  let : Algebra S T := Algebra.TensorProduct.rightAlgebra
  have sq : IsPullback (Sp.map (algebraMap F T)) (Sp.map (algebraMap S T))
      (Sp.map (algebraMap A F)) (Sp.map (algebraMap A S)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A F S)
  have ct := tubes_etale sq (Et.connectedTubes_localization A⁰ (IsFractionRing.injective A F))
  obtain ⟨N,hN⟩ := total_stable dim T F sp hn a
  exact ⟨N,fun m hm => sub_eq_zero.mp (ct.injective ((hN m hm).trans (map_zero _).symm))⟩

section

variable {R F L : Type} [CommRing R] [Field F] [Field L] [Algebra R A]
  [Algebra R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
  [Algebra.IsSeparable F L] [FiniteDimensional F L]

variable (F) in
private lemma stable_of_finite [EtLocalBC.{0}]
    (dim : ringKrullDim A ≤ 2)
    (t : R) [IsLocalization.Away t F] (nt : algebraMap R A t ≠ 0)
    (hn : IsUnit (n : A))
    {Y : Scheme} {p : Y ⟶ Sp A} {s : Y ⟶ Sp L}
    (sq : IsPullback p s (Sp.map (algebraMap R A)) (Sp.map (algebraMap R L)))
    (b : Et.cohom (ZMod n) Y 1) :
    ∃ N : ℕ, ∀ (σ : A →ₐ[R] A), Function.Injective σ →
      PreservesJet σ.toRingHom N →
      ∀ {X : Scheme} (f g : X ⟶ Y), f ≫ p ≫ Sp.map σ.toRingHom = g ≫ p → f ≫ s = g ≫ s →
        (Et.pull _ g).H 1 b = (Et.pull _ f).H 1 b := by
  let D := A ⊗[R] L
  let pr := Sp.map (algebraMap A D)
  let right := Sp.map (Algebra.TensorProduct.includeRight (A := A) (R := R) (B := L)).toRingHom
  have sq' : IsPullback pr right (Sp.map (algebraMap R A)) (Sp.map (algebraMap R L)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A L)
  let v := sq.lift pr right sq'.w
  have vp : v ≫ p = pr := sq.lift_fst ..
  have vs : v ≫ s = right := sq.lift_snd ..
  have : Algebra.Etale R L := by
    have : Algebra.Etale R F := Algebra.Etale.of_isLocalizationAway t
    have := Algebra.FormallyEtale.of_isSeparable F L
    have : Algebra.Etale F L :=
      { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
    exact Algebra.Etale.comp R F L
  obtain ⟨N,hN⟩ := movement_stable dim (spanning_constants R A L F t nt)
    hn ((Et.pull _ v).H 1 b)
  refine ⟨N,fun σ i jet X f g h h' => ?_⟩
  let m := tensorMovement R A L t σ i
  have mp : Sp.map m.up ≫ pr = pr ≫ Sp.map σ.toRingHom := by
    dsimp [pr]
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg _ (RingHom.ext m.comm)
  have ms : Sp.map m.up ≫ right = right := by
    unfold right
    rw [← Sp.map_comp]
    refine congrArg _ (RingHom.ext fun x => ?_)
    change Algebra.TensorProduct.map σ (AlgHom.id R L) (1 ⊗ₜ x) = 1 ⊗ₜ x
    simp
  let u := sq'.lift (f ≫ p) (f ≫ s) (by rw [Category.assoc, Category.assoc, sq.w])
  have up : u ≫ pr = f ≫ p := sq'.lift_fst ..
  have us : u ≫ right = f ≫ s := sq'.lift_snd ..
  have ef : u ≫ v = f := sq.hom_ext (by rw [Category.assoc, vp, up])
    (by rw [Category.assoc, vs, us])
  have eg : u ≫ Sp.map m.up ≫ v = g := by
    apply sq.hom_ext
    · rw [Category.assoc, Category.assoc, vp, mp, ← Category.assoc, up, Category.assoc, h]
    · rw [Category.assoc, Category.assoc, vs, ms, us, h']
  rw [← ef, ← eg, ← Et.extPull_twice, ← Et.extPull_twice, hN m jet, Et.extPull_twice]

end

open Spread

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]

private lemma pull_descends
    {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (T : Tower I) [T.Good]
    {U Y Z : Scheme.{0}} (f : U ⟶ Z) [QuasiCompact f] [QuasiSeparated f]
    (g : ∀ i, T.obj i ⟶ Z) (nat : ∀ {i j} (h : i ≤ j), T.map h ≫ g i = g j)
    {p : Y ⟶ U} {s : Y ⟶ T.obj ⊤} (sq : IsPullback p s f (g ⊤))
    (a : Et.cohom (ZMod n) Y 1) :
    ∃ (i : I), i ≠ ⊤ ∧
      ∃ (Y' : Scheme) (p' : Y' ⟶ U) (s' : Y' ⟶ T.obj i) (r : Y ⟶ Y'),
        IsPullback p' s' f (g i) ∧ r ≫ p' = p ∧ r ≫ s' = s ≫ T.map le_top ∧
          ∃ b, (Et.pull _ r).H 1 b = a := by
  let W (i) := pullback f (g i)
  let P (i) := pullback.fst f (g i)
  let S' (i) := pullback.snd f (g i)
  have Δ (i) : IsPullback (P i) (S' i) f (g i) := IsPullback.of_hasPullback ..
  let m {i j} (h : i ≤ j) : W j ⟶ W i :=
    (Δ i).lift (P j) (S' j ≫ T.map h) (by rw [Category.assoc,nat,(Δ j).w])
  have mp {i j} (h : i ≤ j) : m h ≫ P i = P j := (Δ i).lift_fst ..
  have ms {i j} (h : i ≤ j) : m h ≫ S' i = S' j ≫ T.map h := (Δ i).lift_snd ..
  let V : Tower I :=
    { obj := W
      map := m
      map_refl := fun i => (Δ i).hom_ext (by simp [mp]) (by simp [ms])
      map_comp := fun _ _ => (Δ _).hom_ext (by simp [mp])
        (by rw [Category.assoc,ms,ms, ← Category.assoc, ms, Category.assoc, T.map_comp]) }
  have cart : V.Cartesian T S' := by
    intro i j h
    refine IsPullback.of_right ?_ (ms h) (Δ i)
    rw [mp,nat]
    exact Δ j
  have := cart.good_of_qcqs (fun _ => inferInstance) (fun _ => inferInstance)
  let e : Y ≅ V.obj ⊤ := sq.isoPullback
  obtain ⟨i,b,h⟩ := (Et.isHColim V (ZMod n) 1).surj ((Et.pull _ e.inv).H 1 a)
  have ep : e.hom ≫ P ⊤ = p := by simp [e,P]
  have es : e.hom ≫ S' ⊤ = s := by simp [e,S']
  refine ⟨i,i.2,_,_,_, e.hom ≫ m le_top, Δ i,
    by rw [Category.assoc,mp,ep],
    by rw [Category.assoc,ms, ← Category.assoc, es], b, ?_⟩
  change (Et.pull _ (m (i := (i : I)) le_top)).H 1 b = _ at h
  rw [← Et.extPull_twice,h,Et.extPull_twice]
  simp

/-- Finite-jet invariance.

A is a strictly local regular ring of dimension ≤ 2 over R.
F=R[1/t] is a field; t maps to a nonzerodivisor in A.
L/F is separable algebraic. Y is the scheme-theoretic fiber over L.

Any class a in H¹(Y,Z/n), n invertible in A, is fixed under pullback
by any (injective) R-endomorphism of A preserving a sufficiently high jet.
Stated as equality of two pullbacks, via maps related by that endomorphism. -/
public theorem stable [EtLocalBC.{0}]
    {R L : Type} [CommRing R] [Field L] [Algebra R A] [Algebra R L]
    (dim : ringKrullDim A ≤ 2)
    (F : Type) [Field F] [Algebra R F] [Algebra F L] [IsScalarTower R F L]
    [Algebra.IsSeparable F L]
    (t : R) [IsLocalization.Away t F] (nt : algebraMap R A t ≠ 0)
    (hn : IsUnit (n : A))
    {Y : Scheme} {p : Y ⟶ Sp A} {s : Y ⟶ Sp L}
    (sq : IsPullback p s (Sp.map (algebraMap R A)) (Sp.map (algebraMap R L)))
    (a : Et.cohom (ZMod n) Y 1) :
    ∃ N : ℕ, ∀ (σ : A →ₐ[R] A), Function.Injective σ →
      (∀ x, σ x - x ∈ maximalIdeal A ^ N) →
      ∀ {X : Scheme} (f g : X ⟶ Y), f ≫ p ≫ Sp.map σ.toRingHom = g ≫ p → f ≫ s = g ≫ s →
        (Et.pull _ g).H 1 a = (Et.pull _ f).H 1 a := by
  let T := (RingTower.alg F L).spec
  let D (i : Finset L) := IntermediateField.adjoin F (i : Set L)
  let d : ∀ i, T.obj i ⟶ Sp R := WithTop.recTopCoe
    (Sp.map (algebraMap R L)) (fun i => Sp.map (algebraMap R (D i)))
  have nat : ∀ {i j} (h : i ≤ j), T.map h ≫ d i = d j := by
    intro i j h
    induction i with
    | top =>
      obtain rfl : ⊤ = j := top_unique h |>.symm
      simp
    | coe i =>
      induction j with
      | top => exact (Sp.map_comp (D i).val.toRingHom (algebraMap R (D i))).symm
      | coe j =>
        have le : D i ≤ D j := IntermediateField.adjoin.mono _ _ _
          (WithTop.coe_le_coe.mp h : i ≤ j)
        exact (Sp.map_comp (IntermediateField.inclusion le).toRingHom
          (algebraMap R (D i))).symm
  obtain ⟨i,ne,Y',p',s',r,sq',rp,rs,b,rfl⟩ :=
    pull_descends T _ d nat sq a
  induction i with
  | top => exact (ne rfl).elim
  | coe i =>
    have : FiniteDimensional F (D i) := RingTower.finite_alg F L i
    obtain ⟨N,hN⟩ := stable_of_finite (L := D i) F dim t nt hn sq' b
    refine ⟨N,fun σ h jet X f g h1 h2 => ?_⟩
    rw [Et.extPull_twice,Et.extPull_twice]
    apply hN σ h jet
    · rw [Category.assoc, Category.assoc g, ← Category.assoc r, rp, h1]
    · erw [Category.assoc, Category.assoc g, rs, ← Category.assoc, h2, Category.assoc]

end OAI.NumberTheory.Transcendence.Deep.Jet
