module

public import OAI.NumberTheory.Transcendence.Deep.Kummer.Extension
public import OAI.NumberTheory.Transcendence.Deep.Kummer.Local
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Degree-one purity and Kummer residue

Assume a primitive root and a regular scheme.
Extension of a constant-coefficient H¹ class across a boundary can be
tested at generic boundary points. For a principal divisor, at any
point where its equation is prime, the only obstruction to extension
is the Kummer class of the equation.

Local proof: write the generic class as a symbol of a ring element
minimal w.r.t. division. Each prime dividing that element is a
non-extension point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Et

open CategoryTheory Limits AlgebraicGeometry

lemma evalΓ_ptOs_eq_germ {X : Scheme} (x : X) (t : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ t = X.presheaf.germ ⊤ x trivial t := by
  change (((X.fromSpecStalk x).appTop ≫ (Scheme.ΓSpecIso _).hom) t) = _
  rw [Scheme.fromSpecStalk_appTop]
  simp

variable {X U : Scheme.{0}} {n : ℕ}

namespace Frac

variable {R : Type} [CommRing R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ι" => algebraMap R K

/-- Symbol representative. -/
def Represents (z : KummerRoot n R) (a : cohom (ZMod n) (Sp K) 1)
    (x : R) : Prop :=
  ∃ u : Kˣ, ι x = u ∧ (z.map ι).symbol u = a

variable {z : KummerRoot n R} {a : cohom (ZMod n) (Sp K) 1} {x : R}

lemma exists_rep (z : KummerRoot n R) (a : cohom (ZMod n) (Sp K) 1) :
    ∃ x, Represents z a x := by
  obtain ⟨u, rfl⟩ := (z.map ι).symbol_surjective_local a
  obtain ⟨⟨x,y⟩,h⟩ := IsLocalization.surj (nonZeroDivisors R) (u : K)
  let v := (IsLocalization.map_units K y).unit
  refine ⟨x * y.val^(n-1), u * v^n, ?_, ?_⟩
  · rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, ← h]
    nth_rw 2 [← Nat.sub_add_cancel z.pos]
    rw [pow_succ', mul_assoc]
    rfl
  · rw [KummerRoot.symbol_mul, ((z.map ι).symbol_eq_zero _).mpr ⟨v,rfl⟩, add_zero]

omit [IsFractionRing R K] in
lemma Represents.ne_zero (h : Represents z a x) : x ≠ 0 := by
  obtain ⟨u, h, -⟩ := h
  exact fun hx => u.ne_zero (by rw [← h,hx,map_zero])

lemma exists_min_rep [WfDvdMonoid R] (z : KummerRoot n R) (a : cohom (ZMod n) (Sp K) 1) :
    ∃ x, Represents z a x ∧ ∀ p : R, Prime p → ¬ p^n ∣ x := by
  obtain ⟨x, hx, hmin⟩ := wellFounded_dvdNotUnit.has_min {x | Represents z a x} (exists_rep z a)
  refine ⟨x,hx,?_⟩
  rintro p hp ⟨y,rfl⟩
  have hy : Represents z a y := by
    obtain ⟨u, he, hu⟩ := hx
    rw [map_mul, map_pow] at he
    have he' : ι p ≠ 0 := fun h => u.ne_zero (by rw [← he, h, zero_pow z.pos.ne', zero_mul])
    let w := Units.mk0 _ he'
    refine ⟨u / w^n, ?_, ?_⟩
    · rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
      exact (eq_div_iff (pow_ne_zero _ w.ne_zero)).mpr (by rw [mul_comm]; exact he)
    · rw [KummerRoot.symbol_div, ((z.map ι).symbol_eq_zero _).mpr ⟨w,rfl⟩, sub_zero, hu]
  exact hmin y hy ⟨hy.ne_zero, p^n, fun h => hp.not_isUnit (isUnit_of_dvd_unit
    (dvd_pow_self p z.pos.ne') h), mul_comm ..⟩

omit [IsFractionRing R K] in
lemma Represents.mul {y : R} {b : cohom (ZMod n) (Sp K) 1}
    (hx : Represents z a x) (hy : Represents z b y) :
    Represents z (a+b) (x*y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u*v, by rw [map_mul, hu, hv]; rfl, KummerRoot.symbol_mul ..⟩

lemma Represents.eq_pow [IsIntegrallyClosed R]
    (hx : Represents (K := K) z 0 x) : ∃ y : R, x = y^n := by
  obtain ⟨u, hu, hv⟩ := hx
  obtain ⟨v, rfl⟩ := ((z.map ι).symbol_eq_zero u).mp hv
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.of_pow z.pos (IsIntegrallyClosed.isIntegral_iff.mpr ⟨x,
      show ι x = (v : K)^n from hu⟩))
  exact ⟨y, IsFractionRing.injective R K (by rw [map_pow,hy]; exact hu)⟩

omit [IsFractionRing R K] in
lemma Represents.extAt_of_unit (hx : Represents z a x) (hu : IsUnit x) (p : Sp R) :
    ExtAt (Sp.map ι) a p := by
  obtain ⟨u, h, rfl⟩ := hx
  have t := extAt_pull (Sp.map ι) (z.symbol hu.unit) p
  rw [KummerRoot.pull_symbol,
    show Units.map _ hu.unit = u from Units.ext h] at t
  exact t

omit [IsFractionRing R K] in
private lemma rep_from_unit (p : Ideal R) [p.IsPrime]
    {S : Type} [CommRing S] [Algebra R S] [IsLocalization.AtPrime S p]
    [Algebra S K] [IsScalarTower R S K]
    (u : Sˣ) (z : KummerRoot n R) :
    ∃ x ∉ p, Represents z ((pull _ (Sp.map (algebraMap S K))).H 1
      ((z.map (algebraMap R S)).symbol u)) x := by
  rw [KummerRoot.pull_symbol, ← KummerRoot.map_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨⟨x,y⟩,h⟩ := IsLocalization.surj p.primeCompl (u : S)
  let v := (IsLocalization.map_units S y).unit
  have e : algebraMap R S (x*y.val^(n-1)) = (u*v^n : Sˣ) := by
    rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, ← h]
    nth_rw 2 [← Nat.sub_add_cancel z.pos]
    rw [pow_succ', mul_assoc]
    rfl
  refine ⟨_, (IsLocalization.AtPrime.isUnit_to_map_iff S p _).mp
    (show IsUnit (algebraMap R S _) by rw [e]; exact Units.isUnit _),
    Units.map (algebraMap S K).toMonoidHom (u*v^n), ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_eq R S K, RingHom.comp_apply, e]; rfl
  · rw [map_mul, map_pow, KummerRoot.symbol_mul,
      ((z.map ι).symbol_eq_zero _).mpr ⟨Units.map (algebraMap S K).toMonoidHom v,rfl⟩,
      add_zero]

variable [EtLocalBC.{0}] [IsDomain R] [IsRegularRing R]

lemma rep_of_extAt {x : Sp R} (ha : ExtAt (Sp.map ι) a x) (z : KummerRoot n R) :
    ∃ y ∉ x.asIdeal, Represents z a y := by
  let p : Ideal R := x.asIdeal
  have : p.IsPrime := x.isPrime
  let S := Localization.AtPrime p
  have hu (y : p.primeCompl) : IsUnit (ι y) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      (fun h => y.property (h.symm ▸ p.zero_mem)))
  let : Algebra S K := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl S K
  have : IsRegularRing S := IsRegularLocalRing.isRegularRing S
  have hk := connectedTubes_localization (nonZeroDivisors S) (IsFractionRing.injective S K)
  have w : 𝟙 _ ≫ Sp.map ι =
      Sp.map (algebraMap S K) ≫ Sp.map (algebraMap R S) := by
    rw [Category.id_comp, ← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  have ex : Sp.map (algebraMap R S) (IsLocalRing.closedPoint S) = x :=
    PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal S p)
  obtain ⟨b, hb⟩ := ExtAt.extend_along (a := a) w hk (by rw [ex]; exact ha)
    IsLocalRing.specializes_closedPoint
  obtain ⟨u,rfl⟩ := (z.map (algebraMap R S)).symbol_surjective_local b
  rw [pull_id, Cx.Hom.id_H, AddMonoidHom.id_apply] at hb
  exact hb ▸ rep_from_unit (K := K) p u z

/-- Point of the spectrum given by a prime element. -/
def primePoint {p : R} (hp : Prime p) : Sp R :=
  ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp⟩

lemma Represents.pow_dvd [IsIntegrallyClosed R] (hx : Represents z a x)
    {p : R} (hp : Prime p) (hdvd : p ∣ x) (ha : ExtAt (Sp.map ι) a (primePoint hp)) :
    p^n ∣ x := by
  obtain ⟨y, hy, h⟩ := rep_of_extAt ha.neg z
  replace hy : ¬p ∣ y := fun d => hy (Ideal.mem_span_singleton.mpr d)
  have h' := hx.mul h
  rw [add_neg_cancel] at h'
  obtain ⟨u,hu⟩ := h'.eq_pow
  have : p ∣ u := hp.dvd_of_dvd_pow (hu ▸ dvd_mul_of_dvd_left hdvd y)
  exact hp.pow_dvd_of_dvd_mul_right n hy (hu.symm ▸ pow_dvd_pow_of_dvd this n)

variable [UniqueFactorizationMonoid R]

lemma purity_local (z : KummerRoot n R)
    (ha : ∀ p (hp : Prime p), ExtAt (Sp.map ι) a (primePoint hp)) :
    ∀ x : Sp R, ExtAt (Sp.map ι) a x := by
  obtain ⟨x,hx,h⟩ := exists_min_rep z a
  apply hx.extAt_of_unit
  by_contra hu
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hx.ne_zero
  exact h p hp.prime (hx.pow_dvd hp.prime hd (ha p hp.prime))

lemma residue_local {t : R} (ht : Prime t) {k : cohom (ZMod n) (Sp K) 1}
    (hk : Represents z k t)
    (ha : ∀ p (hp : Prime p), ¬p ∣ t → ExtAt (Sp.map ι) a (primePoint hp)) :
    ∃! r : ZMod n, ∀ x : Sp R, ExtAt (Sp.map ι) (a - r • k) x := by
  obtain ⟨x,hx,h⟩ := exists_min_rep z a
  have hm : FiniteMultiplicity t x := ⟨n-1, by rw [Nat.sub_add_cancel z.pos]; exact h t ht⟩
  let e := multiplicity t x
  obtain ⟨y, hxy, hy⟩ := hm.exists_eq_pow_mul_and_not_dvd
  have huy : IsUnit y := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn
      (fun g => hx.ne_zero (by rw [hxy,g,mul_zero]))
    exact h p hp.prime (hx.pow_dvd hp.prime
      (hxy.symm ▸ dvd_mul_of_dvd_right hd _)
      (ha p hp.prime (fun d => hy ((hp.dvd_symm ht.irreducible d).trans hd))))
  let r : ZMod n := e
  have hr : Represents z (a - r • k) y := by
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hk
    refine ⟨u/v^e, ?_, ?_⟩
    · rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        eq_div_iff (pow_ne_zero _ v.ne_zero), mul_comm, ← hv, ← map_pow, ← map_mul, ← hxy, hu]
    · rw [KummerRoot.symbol_div, KummerRoot.symbol_pow]
      simp only [r, Nat.cast_smul_eq_nsmul]
  refine ⟨r, hr.extAt_of_unit huy, ?_⟩
  intro r' hr'
  have hc := (hr.extAt_of_unit huy (primePoint ht)).sub (hr' (primePoint ht))
  rw [sub_sub_sub_cancel_left, ← sub_smul] at hc
  have : NeZero n := ⟨z.pos.ne'⟩
  let d := (r' - r).val
  have he : (d : ZMod n) = r' - r := ZMod.natCast_zmod_val _
  by_contra hne
  have hd : d ≠ 0 := fun g => hne (sub_eq_zero.mp (by rw [← he, g, Nat.cast_zero]))
  have hrep : Represents z ((r' - r) • k) (t^d) := by
    obtain ⟨u, hu, rfl⟩ := hk
    exact ⟨_, by rw [map_pow, hu, ← Units.val_pow_eq_pow_val],
      by rw [KummerRoot.symbol_pow, ← he, Nat.cast_smul_eq_nsmul]⟩
  exact (ZMod.val_lt (r' - r)).not_ge
    ((pow_dvd_pow_iff ht.ne_zero ht.not_isUnit).mp (hrep.pow_dvd ht (dvd_pow_self t hd) hc))

end Frac

/-! ## Passing to schemes -/

attribute [local irreducible] pull

universe u
section
variable {A : Type u} [AddCommGroup A]
variable {j : U ⟶ X} {a : cohom A U 1} {x : X}

lemma extAt_of_mem [IsOpenImmersion j] (h : x ∈ Set.range j) :
    ExtAt j a x := by
  refine extAt_of_extends (IsPullback.of_hasPullback j j) ?_ a ?_
  · intro p e
    refine ⟨IsOpenImmersion.lift j p.locMap ?_, IsOpenImmersion.lift_fac ..⟩
    rintro _ ⟨z,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map p.locMap.continuous).mem_open
      j.isOpenEmbedding.isOpen_range (by
        change p.locPoint.support ∈ _; rwa [OverPoint.support_locPoint, e])
  · rw [show pullback.fst j j = _ from (cancel_mono j).mp pullback.condition]

lemma exists_generic (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]
    (hX : ∀ x, IsRegularLocalRing (X.Os x)) (x : X)
    (K : Type) [Field K] [Algebra (X.Os x) K] [IsFractionRing (X.Os x) K] :
    ∃ g, g ≫ j = Sp.map (algebraMap (X.Os x) K) ≫ (X.ptOs x).hom := by
  let r := pullback.snd j (X.ptOs x).hom
  have hn : Nonempty (pullback j (X.ptOs x).hom : Scheme) := by
    obtain ⟨p,-⟩ := OverPoint.center_surjective (X := Sp (X.Os x))
      (IsLocalRing.closedPoint (X.Os x))
    have : ConnectedSpace (pullback r p.locMap : Scheme) :=
      connectedTubes_stalk j hX x (IsPullback.of_hasPullback ..) p
    exact Nonempty.map (pullback.fst r p.locMap) inferInstance
  let η := Sp.map (algebraMap (X.Os x) K)
  have : IsDomain (X.Os x) := IsRegularLocalRing.isDomain _
  have : IsDominant η := sp_dominant (IsFractionRing.injective _ _)
  obtain ⟨p,hp⟩ := η.denseRange.exists_mem_open r.isOpenEmbedding.isOpen_range
    (Set.range_nonempty r)
  refine ⟨IsOpenImmersion.lift r η (by rintro _ ⟨q,rfl⟩; rwa [Subsingleton.elim q p]) ≫
    pullback.fst .., ?_⟩
  erw [Category.assoc, pullback.condition, IsOpenImmersion.lift_fac_assoc]

lemma extAt_iff_generic [EtLocalBC.{u}] [IsOpenImmersion j] [QuasiCompact j]
    (hX : IsRegularLocalRing (X.Os x))
    {K : Type} [Field K] [Algebra (X.Os x) K] [IsFractionRing (X.Os x) K]
    {g : Sp K ⟶ U} (w : g ≫ j = Sp.map (algebraMap (X.Os x) K) ≫ (X.ptOs x).hom) :
    ExtAt j a x ↔ ∀ p, ExtAt (Sp.map (algebraMap (X.Os x) K)) ((pull A g).H 1 a) p := by
  constructor
  · intro ha p
    exact (ha.of_specializes (by
      simpa using ((X.ptOs x).specializes_support p))).pull w
  · intro h
    have := IsRegularLocalRing.isRegularRing (X.Os x)
    have := IsRegularLocalRing.isDomain (X.Os x)
    let r := pullback.snd j (X.ptOs x).hom
    let i := pullback.lift g _ w
    have : QuasiCompact (i ≫ r) := by rw [pullback.lift_snd]; infer_instance
    have : IsPreimmersion (i ≫ r) := by
      rw [pullback.lift_snd]; exact IsPreimmersion.of_isLocalization (nonZeroDivisors _)
    have : IsDominant (i ≫ r) := by
      rw [pullback.lift_snd]; exact sp_dominant (IsFractionRing.injective ..)
    have := QuasiCompact.of_comp i r
    have := IsPreimmersion.of_comp i r
    have := IsDominant.of_comp_of_isOpenImmersion i r
    have hi := connectedTubes_of_regular i (fun y => by
      have : IsRegularLocalRing ((Sp (X.Os x)).presheaf.stalk (r y)) := regular_sp (r y)
      exact IsRegularLocalRing.of_ringEquiv
        (asIso (r.stalkMap y)).commRingCatIsoToRingEquiv)
    obtain ⟨b,hb⟩ := (connectedTubes_localization (nonZeroDivisors _)
      (IsFractionRing.injective _ _)).extend h
    refine extAt_of_local (IsPullback.of_hasPullback ..) b (hi.injective ?_)
    rw [extPull_twice, extPull_twice, pullback.lift_fst, pullback.lift_snd, hb]

end

open TopologicalSpace

private lemma gen_dense {T : Type*} [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T]
    {C E : Set T} (hc : IsClosed C) (ho : IsOpen E) {x : T} (hx : x ∈ closure (C ∩ E)) :
    ∃ y ∈ C ∩ E, y ⤳ x := by
  obtain ⟨S, hfin, hclosed, hir, rfl⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  rw [Set.sUnion_eq_biUnion, Set.iUnion₂_inter, hfin.closure_biUnion] at hx
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨y,hy⟩ := QuasiSober.sober (hir s hs) (hclosed s hs)
  obtain ⟨z,hzs,hze⟩ := closure_nonempty_iff.mp ⟨x,hx⟩
  exact ⟨y, ⟨Set.mem_sUnion.mpr ⟨s,hs,hy.mem⟩,
    (hy.specializes hzs).mem_open ho hze⟩,
    hy.specializes (closure_minimal Set.inter_subset_left (hclosed s hs) hx)⟩

private lemma small_prime {R : Type} [CommRing R] [WfDvdMonoid R] {p : R} (hp : Prime p)
    (I : Ideal R) [hI : I.IsPrime] (h : I ≤ Ideal.span {p}) :
    I = Ideal.span {p} ∨ I = ⊥ := by
  by_cases hi : p ∈ I
  · exact Or.inl (h.antisymm ((Ideal.span_singleton_le_iff_mem ..).mpr hi))
  right
  apply le_bot_iff.mp
  intro x hx
  by_contra he
  obtain ⟨z, ⟨hz,hn⟩, hm⟩ := wellFounded_dvdNotUnit.has_min {y | y ∈ I ∧ y ≠ 0} ⟨x,hx,he⟩
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp (h hz)
  have hw : w ≠ 0 := fun h => hn (by rw [h,mul_zero])
  exact hm w ⟨(hI.mem_or_mem hz).resolve_left hi, hw⟩ ⟨hw,p,hp.not_isUnit,mul_comm ..⟩

variable [EtLocalBC.{0}]
variable (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]
    (hX : ∀ x, IsRegularLocalRing (X.Os x))
    (z : KummerRoot.On n X) (a : cohom (ZMod n) U 1)

include hX z in
/-- An extension test: the extension locus must meet the boundary densely. -/
theorem extend_of_dense [NoetherianSpace X]
    (ha : (Set.range j)ᶜ ⊆ closure ((Set.range j)ᶜ ∩ {x | ExtAt j a x})) :
    ∃ b, (pull (ZMod n) j).H 1 b = a := by
  refine (connectedTubes_of_regular j hX).extend fun x => ?_
  have := IsRegularLocalRing.isRegularRing (X.Os x)
  have := IsRegularLocalRing.isDomain (X.Os x)
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  obtain ⟨g,w⟩ := exists_generic j hX x (FractionRing (X.Os x))
  apply (extAt_iff_generic (hX x) w).mpr
  apply Frac.purity_local (z.map (X.ptOs x).evalΓ)
  intro p hp
  apply ExtAt.pull _ w
  let r : Sp (X.Os x) ⟶ X := X.fromSpecStalk x
  have : IsPreimmersion r := inferInstanceAs (IsPreimmersion (X.fromSpecStalk x))
  let y := r (Frac.primePoint hp)
  by_cases hy : y ∈ Set.range j
  · exact extAt_of_mem hy
  obtain ⟨q, ⟨hq,hqa⟩, hsp⟩ := gen_dense j.isOpenEmbedding.isOpen_range.isClosed_compl
    (isOpen_extAt j a) (ha hy)
  have rr : Set.range r = {t | t ⤳ x} := Scheme.range_fromSpecStalk
  obtain ⟨q,rfl⟩ : q ∈ Set.range r := by
    rw [rr]
    refine hsp.trans ?_
    have t : y ∈ Set.range r := ⟨_,rfl⟩
    rw [rr] at t; exact t
  have : q.asIdeal.IsPrime := q.isPrime
  rcases small_prime hp q.asIdeal
      ((PrimeSpectrum.le_iff_specializes q (Frac.primePoint hp)).mpr
      (r.isEmbedding.isInducing.specializes_iff.mp hsp)) with h|h
  · rwa [← show q = Frac.primePoint hp from PrimeSpectrum.ext h]
  · exfalso
    let s := Sp.map (algebraMap (X.Os x) (FractionRing (X.Os x)))
    have hh : q ⤳ s default := (PrimeSpectrum.le_iff_specializes ..).mp
      (show q.asIdeal ≤ _ by rw [h]; exact bot_le)
    apply hq
    refine (hh.map r.continuous).mem_open j.isOpenEmbedding.isOpen_range ?_
    exact ⟨g default, by rw [← Scheme.Hom.comp_apply, w]; rfl⟩

omit [EtLocalBC] in
lemma pt_mem_basicOpen {R : Type} [CommRing R] (p : X.pt R) (s : Γ(X, ⊤)) (x : Sp R) :
    p.hom x ∈ X.basicOpen s ↔ p.evalΓ s ∉ x.asIdeal := by
  change x ∈ (p.hom ⁻¹ᵁ X.basicOpen s) ↔ _
  rw [Scheme.Hom.preimage_basicOpen]
  change x ∈ (Spec (.of R)).basicOpen _ ↔ _
  erw [basicOpen_eq_of_affine' (p.hom.appTop s)]
  rfl

omit [EtLocalBC] [IsOpenImmersion j] [QuasiCompact j] [IsDominant j] in
lemma represents_kummer (t : Γ(X, ⊤)) (u : Γ(U, ⊤)ˣ) (hu : j.appTop t = u)
    (x : X) {K : Type} [Field K] [Algebra (X.Os x) K] {g : Sp K ⟶ U}
    (w : g ≫ j = Sp.map (algebraMap (X.Os x) K) ≫ (X.ptOs x).hom) :
    Frac.Represents (z.map (X.ptOs x).evalΓ)
      ((pull _ g).H 1 ((z.pull j).kummer u)) ((X.ptOs x).evalΓ t) := by
  let v : U.pt K := ⟨g⟩
  have eqn (s : Γ(X, ⊤)) :
      algebraMap (X.Os x) K ((X.ptOs x).evalΓ s) = v.evalΓ (j.appTop s) := by
    rw [← Scheme.pt.evalΓ_map, ← show j.pt v = (X.ptOs x).map (algebraMap _ K) from Scheme.pt.ext w,
      Scheme.pt.evalΓ_pt]
  refine ⟨v.evalUnit u, by rw [eqn, hu]; rfl, ?_⟩
  rw [show ((z.map (X.ptOs x).evalΓ).map (algebraMap (X.Os x) K)) =
    (z.pull j).map v.evalΓ from KummerRoot.ext (eqn z.ζ)]
  exact (KummerRoot.pull_kummer_pt _ _ v).symm

include hX in
/-- Local residue at a principal boundary defined by an equation
prime at x. -/
theorem residue (t : Γ(X, ⊤)) (hrange : (X.basicOpen t : Set X) ⊆ Set.range j)
    (u : Γ(U, ⊤)ˣ) (hu : j.appTop t = u)
    {x : X} (ht : Prime ((X.ptOs x).evalΓ t)) :
    ∃! r : ZMod n, ExtAt j (a - r • (z.pull j).kummer u) x := by
  have := IsRegularLocalRing.isRegularRing (X.Os x)
  have := IsRegularLocalRing.isDomain (X.Os x)
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  obtain ⟨g,w⟩ := exists_generic j hX x (FractionRing (X.Os x))
  simp only [extAt_iff_generic (hX x) w, map_sub, (pull_linear (ZMod n) (ZMod n) g).H_smul]
  apply Frac.residue_local ht (represents_kummer j z t u hu x w)
  intro p hp hn
  apply ExtAt.pull _ w
  exact extAt_of_mem (hrange ((pt_mem_basicOpen ..).mpr
    (fun h => hn (Ideal.mem_span_singleton.mp h))))

include hX in
theorem extAt_kummer_sub (s t : Γ(X, ⊤))
    (u v : Γ(U, ⊤)ˣ) (hu : j.appTop s = u) (hv : j.appTop t = v)
    (x : X) (h : Associated ((X.ptOs x).evalΓ s) ((X.ptOs x).evalΓ t)) :
    ExtAt j ((z.pull j).kummer u - (z.pull j).kummer v) x := by
  obtain ⟨d, hd⟩ := h.symm
  have := IsRegularLocalRing.isDomain (X.Os x)
  obtain ⟨g,w⟩ := exists_generic j hX x (FractionRing (X.Os x))
  apply (extAt_iff_generic (hX x) w).mpr
  obtain ⟨r,hr,er⟩ := represents_kummer j z s u hu x w
  obtain ⟨q,hq,eq⟩ := represents_kummer j z t v hv x w
  rw [map_sub, ← er, ← eq, ← KummerRoot.symbol_div]
  apply Frac.Represents.extAt_of_unit (z := z.map (X.ptOs x).evalΓ) _ d.isUnit
  refine ⟨r/q, ?_, rfl⟩
  rw [Units.val_div_eq_div_val, eq_div_iff q.ne_zero,
    mul_comm, ← hq, ← map_mul, hd, hr]

end OAI.NumberTheory.Transcendence.Et
