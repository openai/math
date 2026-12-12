module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-! # Extension to nil thickenings

Smooth coordinates lift along nil thickenings, not necessarily
nilpotent. Étale coordinates give uniqueness; in fact two lifts
agree as soon as their reductions agree modulo an ideal contained
in the Jacobson radical.

Finally, a global lifting result for étale morphisms through any
universal homeomorphism. The proof is topological: a section after
base change is open. Thus its image comes from an open downstairs;
this open is itself isomorphic to the base by Mathlib's results on
universal injectivity, unramified morphisms and flat monomorphisms.
-/

@[expose] public section
noncomputable section

namespace RingHom

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {p : B →+* C} {ι : Type*} {z : ι → A}

section uniqueness

variable {a b : A →+* B}

lemma UnramCoord.ext_idempotent (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ∀ e ∈ ker p, IsIdempotentElem e → e = 0)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b := by
  let I := Ideal.span ((fun x ↦ a x - b x) '' ft.finset)
  have fg : I.FG := Submodule.fg_span (ft.finset.finite_toSet.image _)
  have hle : I ≤ ker p := by
    rw [Ideal.span_le]
    rintro _ ⟨x, _, rfl⟩
    exact mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact RingHom.congr_fun he x)
  have hI : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp b :=
    ft.ext (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
      fun x hx ↦ Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨x, hx, rfl⟩)
  have sq : I ^ 2 ≤ I := Ideal.pow_le_self (by decide)
  have nilp : IsNilpotent (ker (Ideal.Quotient.factor sq)) := by
    use 2
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  let q := Ideal.Quotient.mk (I ^ 2)
  have hq : q.comp a = q.comp b :=
    hu.ext nilp (by simpa [← RingHom.comp_assoc, q] using hI)
      (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab])
      (fun i ↦ congrArg _ (hz i))
  have hidem : I ^ 2 = I :=
    sq.antisymm (Ideal.span_le.mpr (by
      rintro _ ⟨x, _, rfl⟩
      exact Ideal.Quotient.eq.mp (RingHom.congr_fun hq x)))
  obtain ⟨e, he, eI⟩ := (Ideal.isIdempotentElem_iff_of_fg _ fg).mp (by
    rw [IsIdempotentElem, ← pow_two, hidem])
  have eq : I = ⊥ := by
    rw [eI] at hle ⊢
    rw [hp _ (hle (Submodule.mem_span_singleton_self _)) he, Submodule.span_zero_singleton]
  exact RingHom.ext fun x ↦ sub_eq_zero.mp (show a x - b x ∈ (⊥ : Ideal B) by
    rw [← eq]
    exact Ideal.Quotient.eq.mp (RingHom.congr_fun hI x))

lemma UnramCoord.ext_jacobson (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ker p ≤ (⊥ : Ideal B).jacobson)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b := by
  refine hu.ext_idempotent ft (fun e he hid ↦ ?_) he hab hz
  exact (Ideal.mem_jacobson_bot.mp (hp he) (-1)).mul_left_eq_zero.mp
    (by rw [mul_neg_one, mul_add, mul_neg, hid.eq, mul_one, neg_add_cancel])

lemma UnramCoord.ext_nil (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (hp : ker p ≤ nilradical B)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (hp.trans Ideal.radical_le_jacobson) he hab hz

lemma UnramCoord.ext_local [IsLocalRing B] [Nontrivial C]
    (hu : f.UnramCoord z) (ft : f.EssFiniteType)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  hu.ext_jacobson ft (by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (ker_ne_top _)) he hab hz

lemma FormallyUnramified.ext_jacobson (h : f.FormallyUnramified) (ft : f.EssFiniteType)
    (hp : ker p ≤ (⊥ : Ideal B).jacobson)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f) : a = b :=
  (h.unramCoord Empty.elim).ext_jacobson ft hp he hab isEmptyElim

lemma FormallyUnramified.ext_local [IsLocalRing B] [Nontrivial C]
    (h : f.FormallyUnramified) (ft : f.EssFiniteType)
    (he : p.comp a = p.comp b) (hab : a.comp f = b.comp f) : a = b :=
  (h.unramCoord Empty.elim).ext_local ft he hab isEmptyElim

end uniqueness

open MvPolynomial

/-- A solution of a finite presentation modulo a kernel
descends modulo a finitely generated subideal. -/
lemma FinitePresentation.exists_lift_fg (fp : f.FinitePresentation)
    (surj : Function.Surjective p)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ (I : Ideal B) (_ : I.FG) (g : B ⧸ I →+* C),
      g.comp (Ideal.Quotient.mk I) = p ∧
      ∃ b : A →+* B ⧸ I, g.comp b = a ∧ b.comp f = (Ideal.Quotient.mk I).comp r := by
  let := f.toAlgebra
  have : Algebra.FinitePresentation R A := fp
  obtain ⟨n, e, se, fg⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  let q := e.toRingHom
  have qf : q.comp MvPolynomial.C = f := e.comp_algebraMap
  choose v hv using fun i ↦ surj (a (q (X i)))
  let t := eval₂Hom r v
  have tf : t.comp MvPolynomial.C = r := eval₂Hom_comp_C ..
  have pt : p.comp t = a.comp q := by
    refine ringHom_ext' (by rw [RingHom.comp_assoc, RingHom.comp_assoc, qf, tf, h])
      fun i ↦ ?_
    simpa [t] using hv i
  let I := (ker q).map t
  have hi : I ≤ ker p := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change (p.comp t) x = 0
    rw [pt, comp_apply, mem_ker.mp hx, map_zero]
  let k := Ideal.Quotient.mk I
  let g := Ideal.Quotient.lift I p (fun _ hx ↦ hi hx)
  have gk : g.comp k = p := rfl
  have hk : ker q ≤ ker (k.comp t) :=
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let b := q.liftOfSurjective se ⟨k.comp t, hk⟩
  have bq : b.comp q = k.comp t := q.liftOfSurjective_comp ..
  refine ⟨I, Ideal.FG.map fg t, g, gk, b, (cancel_right (f := q) se).mp ?_, ?_⟩
  · rw [RingHom.comp_assoc, bq, ← RingHom.comp_assoc, gk, pt]
  · rw [← qf, ← RingHom.comp_assoc, bq, RingHom.comp_assoc, tf]

lemma FormallySmooth.lift_nil (hf : f.FormallySmooth) (fp : f.FinitePresentation)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  obtain ⟨I, fg, g, hg, c, gc, cf⟩ := fp.exists_lift_fg surj h
  have hi : I ≤ ker p := by
    intro x hx
    rw [← hg, mem_ker, comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have nilp : IsNilpotent (ker (Ideal.Quotient.mk I)) := by
    rw [Ideal.mk_ker]
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hi.trans hp) fg
    exact ⟨n, le_bot_iff.mp hn⟩
  obtain ⟨b, hb, bf⟩ := hf.lift Ideal.Quotient.mk_surjective nilp cf.symm
  exact ⟨b, by rw [← hg, RingHom.comp_assoc, hb, gc], bf⟩

lemma FormalCoord.lift_nil [_root_.Finite ι] (hf : f.FormalCoord z) (fp : f.FinitePresentation)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  have : (eval₂Hom f z).FinitePresentation :=
    .of_comp_finiteType MvPolynomial.C (by rwa [eval₂Hom_comp_C])
      (finiteType_algebraMap.mpr inferInstance)
  obtain ⟨b, pb, hb⟩ := FormallySmooth.lift_nil hf this surj hp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  exact ⟨b, pb, RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hb (MvPolynomial.C x),
    fun i ↦ by simpa using RingHom.congr_fun hb (X i)⟩

lemma Etale.lift_nil (hf : f.Etale)
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃! b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  let := f.toAlgebra
  have : Algebra.Etale R A := hf
  have fp : f.FinitePresentation := inferInstanceAs (Algebra.FinitePresentation R A)
  obtain ⟨b, pb, hb⟩ := hf.formallyEtale.formallySmooth.lift_nil fp surj hp h
  exact ⟨b, ⟨pb, hb⟩, fun c ⟨pc, hc⟩ ↦
    hf.formallyEtale.formallyUnramified.ext_jacobson
      ((FiniteType.of_finitePresentation fp).essFiniteType)
      (hp.trans Ideal.radical_le_jacobson) (pc.trans pb.symm) (hc.trans hb.symm)⟩

private lemma local_of_nil (surj : Function.Surjective p) (hp : ker p ≤ nilradical B) :
    IsLocalHom p := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨b, rfl⟩ := surj y
  have h : IsNilpotent (1 - x * b) :=
    mem_nilradical.mp (hp (by rw [mem_ker, map_sub, map_one, map_mul, hy, sub_self]))
  have hu : IsUnit (x * b) := by simpa using h.isUnit_one_sub
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  exact .of_mul_eq_one (b * c) (by rwa [← mul_assoc])

private lemma localization_lift [Algebra R A] (M : Submonoid R) [IsLocalization M A]
    (surj : Function.Surjective p) (hp : ker p ≤ nilradical B)
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp (algebraMap R A)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp (algebraMap R A) = r := by
  have := local_of_nil surj hp
  have hr (x : M) : IsUnit (r x) := by
    rw [← isUnit_map_iff p, ← comp_apply, h]
    exact (IsLocalization.map_units _ x).map a
  let b : A →+* B := IsLocalization.lift hr
  have hb : b.comp (algebraMap R A) = r := RingHom.ext (IsLocalization.lift_eq hr)
  exact ⟨b, IsLocalization.ringHom_ext M (by rw [RingHom.comp_assoc, hb, h]), hb⟩

end RingHom

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {X S : Scheme.{u}} {x : X} {ι : Type*}

namespace Scheme.Hom

variable {f : X ⟶ S}

section

variable {B C : Type*} [CommRing B] [CommRing C] {p : B →+* C}
  {z : ι → X.Os x}

lemma Coord.lift_mapOs_nil [Finite ι] (hf : f.Coord x z)
    (surj : Function.Surjective p) (hp : RingHom.ker p ≤ _root_.nilradical B)
    {r : S.Os (f x) →+* B} {a : X.Os x →+* C} (h : p.comp r = a.comp (f.mapOs x))
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : X.Os x →+* B, p.comp b = a ∧ b.comp (f.mapOs x) = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V, hxV, e, t, -, hV, ht, fp, hc⟩ :=
    hf.exists_affine hU hx (W := ⊤) trivial
  obtain ⟨b, pb, hb, hz⟩ := hc.lift_nil fp surj hp
    (r := r.comp (S.germOs U _ hx)) (a := a.comp (X.germOs V _ hxV))
    (by rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, comp_germOs_appLE _ e hxV,
      RingHom.comp_assoc]) v (by simpa only [RingHom.comp_apply, ht])
  let := (X.germOs V x hxV).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk _
  obtain ⟨c, pc, cb⟩ := RingHom.localization_lift (a := a)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl surj hp pb
  change c.comp (X.germOs ..) = b at cb
  refine ⟨c, pc, ?_, fun i ↦ by rw [← ht, ← RingHom.comp_apply, cb, hz]⟩
  let := (S.germOs U (f x) hx).toAlgebra
  have : IsLocalization.AtPrime (S.Os (f x)) (hU.primeIdealOf ⟨_, hx⟩).asIdeal :=
    hU.isLocalization_stalk _
  apply IsLocalization.ringHom_ext (hU.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl
  change (c.comp _).comp (S.germOs U _ hx) = _
  rw [RingHom.comp_assoc, comp_germOs_appLE _ e hxV, ← RingHom.comp_assoc, cb]
  exact hb

lemma Chart.ext_mapOs_nil (hf : f.Chart x z)
    (hp : RingHom.ker p ≤ _root_.nilradical B)
    {a b : X.Os x →+* B} (he : p.comp a = p.comp b)
    (h : a.comp (f.mapOs x) = b.comp (f.mapOs x))
    (hz : ∀ i, a (z i) = b (z i)) :
    a = b :=
  hf.formal.unramCoord.ext_nil hf.fpAt.essFiniteType hp he h hz

lemma SmoothAt.lift_mapOs_nil (hf : f.SmoothAt x)
    (surj : Function.Surjective p) (hp : RingHom.ker p ≤ _root_.nilradical B)
    {r : S.Os (f x) →+* B} {a : X.Os x →+* C} (h : p.comp r = a.comp (f.mapOs x)) :
    ∃ b : X.Os x →+* B, p.comp b = a ∧ b.comp (f.mapOs x) = r :=
  let ⟨b, hb, hb', _⟩ := ((coord_empty (z := Empty.elim)).mpr hf).lift_mapOs_nil
    surj hp h Empty.elim isEmptyElim
  ⟨b, hb, hb'⟩

end

open Scheme.pt

variable {B C : Type u} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
  {p : B →+* C}

omit [IsLocalRing B] in
private lemma ptOs_map (r : X.Os x →+* B) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

lemma Coord.lift_nil [Finite ι] (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    (surj : Function.Surjective p) (nilp : RingHom.ker p ≤ _root_.nilradical B)
    {r : S.pt B} {a : X.pt C} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.lift_mapOs_nil surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_map, hb, ptOs_map_evalOs'],
    fun i ↦ by rw [eval_def' _ _ hs', evalOs'_ptOs_map, hz]⟩

lemma pt_ext_of_unramCoord_local (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    (ft : (f.mapOs x).EssFiniteType) [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext_local (p := p) ft
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_map, ptOs_map_evalOs', ← ptOs_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma Chart.ext_local (z : ι → X.Raw) (hf : f.Chart x (fun i ↦ z i x))
    [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b :=
  pt_ext_of_unramCoord_local z hf.formal.unramCoord hf.fpAt.essFiniteType hx hp he hz

lemma SmoothAt.lift_nil (hf : f.SmoothAt x)
    (surj : Function.Surjective p) (nilp : RingHom.ker p ≤ _root_.nilradical B)
    {r : S.pt B} {a : X.pt C} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r :=
  let ⟨b, hb, hb', _⟩ := Coord.lift_nil Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  ⟨b, hb, hb'⟩

lemma EtaleAt.ext_local (hf : f.EtaleAt x) [IsLocalHom p]
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) : a = b :=
  Chart.ext_local Empty.elim (chart_empty.mpr hf) hx hp he isEmptyElim

end Scheme.Hom

section etale

open Limits

variable {Y T : Scheme.{u}}

lemma FormallyUnramified.hom_ext_of_surjective
    (f : X ⟶ S) [FormallyUnramified f] [LocallyOfFiniteType f]
    (i : Y ⟶ T) [Surjective i] {a b : T ⟶ X}
    (hi : i ≫ a = i ≫ b) (he : a ≫ f = b ≫ f) : a = b := by
  have h : (i ≫ a) ≫ pullback.diagonal f = i ≫ pullback.lift a b he :=
    pullback.hom_ext (by simp [pullback.lift_fst]) (by simpa [pullback.lift_snd] using hi)
  have hr : Set.range (pullback.lift a b he) ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨y, rfl⟩ := i.surjective t
    exact ⟨(i ≫ a) y, congr($h y)⟩
  obtain ⟨c, e⟩ : ∃ c, c ≫ pullback.diagonal f = pullback.lift a b he :=
    ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
  have ha : c = a := by simpa [pullback.lift_fst] using e =≫ pullback.fst f f
  have hb : c = b := by simpa [pullback.lift_snd] using e =≫ pullback.snd f f
  exact ha.symm.trans hb

namespace Etale

lemma isOpenImmersion_section (f : X ⟶ S) [Etale f] (s : S ⟶ X)
    (hs : s ≫ f = 𝟙 S) : IsOpenImmersion s :=
  have : Etale (s ≫ f) := hs.symm ▸ (inferInstance : Etale (𝟙 S))
  have := Etale.of_comp s f
  have := mono_of_mono_fac hs
  .of_flat_of_mono s

variable {f : X ⟶ S} [Etale f] {i : Y ⟶ S} {a : Y ⟶ X}

set_option backward.isDefEq.respectTransparency.types false in
private lemma open_range [UniversallyInjective i] [UniversallyClosed i] [Surjective i]
    (ha : a ≫ f = i) :
    IsOpen (Set.range a) := by
  let s : Y ⟶ pullback f i := pullback.lift a (𝟙 _) (by simpa using ha)
  have hs := isOpenImmersion_section (pullback.snd f i) s (pullback.lift_snd ..)
  let j := pullback.fst f i
  have : UniversallyInjective j := MorphismProperty.pullback_fst _ _ inferInstance
  have e : s ≫ j = a := pullback.lift_fst ..
  rw [← e]
  change IsOpen (Set.range (j ∘ s))
  rw [Set.range_comp]
  rw [← isClosed_compl_iff, ← Set.image_compl_eq (show Function.Bijective j from
    ⟨j.injective, j.surjective⟩)]
  exact j.isClosedMap _ s.isOpenEmbedding.isOpen_range.isClosed_compl

end Etale

lemma UniversallyInjective.of_comp_surjective (a : Y ⟶ X) (f : X ⟶ S)
    [Surjective a] [UniversallyInjective (a ≫ f)] : UniversallyInjective f := by
  constructor
  intro X' S' b c g sq x y h
  have : UniversallyInjective (pullback.fst b a ≫ g) :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective)
      ((IsPullback.of_hasPullback b a).paste_horiz sq).flip inferInstance
  obtain ⟨x, rfl⟩ := (pullback.fst b a).surjective x
  obtain ⟨y, rfl⟩ := (pullback.fst b a).surjective y
  exact congrArg _ ((pullback.fst b a ≫ g).injective h)

private lemma iso_surj_open (f : X ⟶ S) [Surjective f] [IsOpenImmersion f] : IsIso f :=
  have : Epi f.base := ConcreteCategory.epi_of_surjective _ f.surjective
  IsOpenImmersion.isIso f

lemma Etale.open_of_universallyInjective (f : X ⟶ S) [Etale f] [UniversallyInjective f] :
    IsOpenImmersion f :=
  have : Surjective (pullback.diagonal f) := (UniversallyInjective.iff_diagonal f).mp inferInstance
  have : Mono f := (pullback.isIso_diagonal_iff f).mp (iso_surj_open _)
  .of_flat_of_mono f

private lemma Etale.lift_section {f : X ⟶ S} [Etale f] {i : Y ⟶ S}
    [Surjective i] [UniversallyInjective i] [UniversallyClosed i]
    {a : Y ⟶ X} (ha : a ≫ f = i) :
    ∃ b : S ⟶ X, i ≫ b = a ∧ b ≫ f = 𝟙 S := by
  let U : X.Opens := ⟨_, open_range ha⟩
  have hr : Set.range a = Set.range U.ι := U.range_ι.symm
  let c := IsOpenImmersion.lift U.ι a hr.le
  have hc : c ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  have : Surjective c := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := hr.ge ⟨x, rfl⟩
    rw [← hc] at hy
    exact ⟨y, U.ι.injective hy⟩
  let g := U.ι ≫ f
  have e : c ≫ g = i := by unfold g; rw [← Category.assoc, hc, ha]
  have : UniversallyInjective (c ≫ g) := by rw [e]; infer_instance
  have := UniversallyInjective.of_comp_surjective c g
  have := open_of_universallyInjective g
  have : Surjective g := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := i.surjective y
    rw [← e] at hx
    exact ⟨c x, hx⟩
  have := iso_surj_open g
  exact ⟨inv g ≫ U.ι, by rw [← e, Category.assoc, IsIso.hom_inv_id_assoc, hc],
    by rw [Category.assoc]; exact IsIso.inv_hom_id _⟩

lemma Etale.lift_homeo {f : X ⟶ S} [Etale f] {i : Y ⟶ T}
    [Surjective i] [UniversallyInjective i] [UniversallyClosed i]
    {a : Y ⟶ X} {r : T ⟶ S} (he : a ≫ f = i ≫ r) :
    ∃! b : T ⟶ X, i ≫ b = a ∧ b ≫ f = r := by
  obtain ⟨s, hs, hr⟩ := lift_section (pullback.lift_snd a i he)
  let b := s ≫ pullback.fst f r
  have hb : i ≫ b = a := by
    unfold b
    rw [← Category.assoc, hs, pullback.lift_fst]
  have h : b ≫ f = r := by
    unfold b
    rw [Category.assoc, pullback.condition, ← Category.assoc, hr, Category.id_comp]
  exact ⟨b, ⟨hb, h⟩, fun c ⟨hc, e⟩ ↦
    FormallyUnramified.hom_ext_of_surjective f i (hc.trans hb.symm) (e.trans h.symm)⟩

end etale

end AlgebraicGeometry
