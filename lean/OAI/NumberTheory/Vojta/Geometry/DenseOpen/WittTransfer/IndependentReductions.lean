module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ScalarProbes
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.BoundedProbes
import OAI.NumberTheory.Transcendence.Fields.Disjoint
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Construction of independent reductions; proof of the reduction principle

Includes a code adaptation (ultraproduct algebraically closed) from
`Transcendence.Deep.Primitive.UltraPair`.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
namespace Growth

open Filter MvPolynomial

section Ultra

variable {I : Type} (u : Ultrafilter I) {F : I → Type} [∀ i, Field (F i)]

-- Code adapted from Transcendence/Deep/Primitive/UltraPair.lean
-- (`FieldProduct` instance); avoids large imports.
theorem ultra_closed [∀ i, IsAlgClosed (F i)] : IsAlgClosed (Ultrafield u F) := by
  apply IsAlgClosed.of_exists_root
  intro p hp h
  let m := Ultrafield.mk (u := u) (F := F)
  have hl : p ∈ Polynomial.lifts m :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr fun _ => Ultrafield.mk_surjective _
  obtain ⟨q, rfl, _, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  choose x hx using fun i => IsAlgClosed.exists_root (q.map (Pi.evalRingHom F i))
    (by rw [hq.degree_map, ← hq.degree_map m]; exact h.degree_pos.ne')
  have h0 : q.eval x = 0 := by
    funext i
    exact (Polynomial.eval_map_apply (Pi.evalRingHom F i) x).symm.trans (hx i)
  exact ⟨m x, by rw [Polynomial.eval_map_apply, h0, map_zero]⟩

theorem ultra_charZero (p : I → ℕ) [∀ i, CharP (F i) (p i)] (h : Tendsto p u atTop) :
    CharZero (Ultrafield u F) where
  cast_injective m n e := by
    have : Ultrafield.mk (u := u) (F := F) m = Ultrafield.mk n := by
      rw [map_natCast, map_natCast, e]
    obtain ⟨i, he, hm, hn⟩ := ((Ultrafield.mk_eq_mk.mp this).and
      ((h.eventually (eventually_gt_atTop m)).and (h.eventually (eventually_gt_atTop n)))).exists
    exact CharP.natCast_injOn_Iio (F i) (p i) hm hn (by simpa only [Pi.natCast_apply] using he)

end Ultra

theorem rat_datum : Nonempty (UltraDatum ℚ) := by
  choose p hp hpr using Nat.exists_infinite_primes
  have prime (i) : Fact (p i).Prime := ⟨hpr i⟩
  let u := Ultrafilter.of (atTop (α := ℕ))
  have large : Tendsto p u atTop :=
    (tendsto_atTop_mono hp tendsto_id).mono_left (Ultrafilter.of_le _)
  let F (i) := AlgebraicClosure (ZMod (p i))
  have hchar (i) : CharP (F i) (p i) := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod (p i)) (F i)) _ (hpr i).ne_zero
  have := ultra_charZero (F := F) u p large
  exact ⟨{
    I := ℕ
    u := u
    p := p
    prime := prime
    large := large
    k' := F
    incl := Rat.castHom _
  }⟩

variable {k G : Type} [Field k] [Field G] [Algebra k G]
variable (U : UltraDatum k) {σ : Type}

local notation "Uk" => Ultrafield U.u U.k'

section InternalVars
variable {F : U.I → Type} [∀ i, Field (F i)] [∀ i, Algebra (U.k' i) (F i)]
variable (ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] F i)

/-- Natural inclusion on the internal fields. -/
def base (F : U.I → Type) [∀ i, Field (F i)] [∀ i, Algebra (U.k' i) (F i)] :
    Uk →+* Ultrafield U.u F :=
  Ultrafield.map (fun i => algebraMap (U.k' i) (F i))

def vars : σ → Ultrafield U.u F :=
  fun s => Ultrafield.mk (fun i => ev i (X s))

theorem comp_standard {R : Type} [CommRing R] (e : R →+* Uk) :
    (Ultrafield.map (fun i => (ev i).toRingHom)).comp (standard σ e) =
      eval₂Hom ((base U F).comp e) (vars U ev) := by
  have : (fun i => (ev i).toRingHom.comp C) = (fun i => algebraMap (U.k' i) (F i)) := by
    funext i
    ext x
    exact (ev i).commutes x
  rw [standard_comp, this]
  rfl

theorem vars_ai (hinj : ∀ i, Function.Injective (ev i)) :
    letI := (base U F).toAlgebra
    AlgebraicIndependent Uk (vars U ev) := by
  let := (base U F).toAlgebra
  change Function.Injective (eval₂Hom ((base U F).comp (RingHom.id Uk)) (vars U ev))
  rw [← comp_standard]
  exact (ultra_map_injective (g := fun i => (ev i).toRingHom) hinj).comp
    (standard_injective (RingHom.injective _))

end InternalVars

def Realizes (E : ExtensionDatum U G) (t : σ → G) : Prop :=
  ∃ ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] (E.G' i),
    (∀ i, Function.Injective (ev i)) ∧ E.incl ∘ t = vars U ev

theorem big (k σ : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F), IsAlgClosed F ∧
      ∃ ev : MvPolynomial σ k →ₐ[k] F, Function.Injective ev := by
  let K := FractionRing (MvPolynomial σ k)
  let F := AlgebraicClosure K
  let i := IsScalarTower.toAlgHom k (MvPolynomial σ k) K
  let j := IsScalarTower.toAlgHom k K F
  exact ⟨F, inferInstance, inferInstance, inferInstance, j.comp i,
    j.injective.comp (IsFractionRing.injective _ K)⟩

theorem extension {t : σ → G} (ht : IsTranscendenceBasis k t) :
    ∃ E : ExtensionDatum U G, Realizes U E t := by
  choose F fld alg closed hb using fun i => big (U.k' i) σ
  choose ev hinj using hb
  have char (i) : CharP (F i) (U.p i) :=
    CharP.of_ringHom_of_ne_zero (algebraMap (U.k' i) (F i)) _ (U.prime i).out.ne_zero
  let := U.incl.toAlgebra
  let := (base U F).toAlgebra
  let := ((base U F).comp U.incl).toAlgebra
  have : IsScalarTower k Uk (Ultrafield U.u F) := IsScalarTower.of_algebraMap_eq' rfl
  have hai : AlgebraicIndependent k (vars U ev) :=
    AlgebraicIndependent.restrictScalars (algebraMap k Uk).injective (vars_ai U ev hinj)
  have := ultra_closed (F := F) U.u
  obtain ⟨f, hf⟩ := OAI.NumberTheory.Transcendence.Fields.exists_algHom_tb ht hai
  exact ⟨{
      G' := F
      incl := f.toRingHom
      commutes := f.commutes
    }, ev, hinj, funext hf⟩

theorem datum (k : Type) [Field k] [CharZero k] : Nonempty (UltraDatum k) := by
  let := (Rat.castHom k).toAlgebra
  obtain ⟨U⟩ := rat_datum
  obtain ⟨_, ht⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨E, _⟩ := extension U ht
  exact ⟨{
    I := U.I
    u := U.u
    p := U.p
    prime := U.prime
    large := U.large
    k' := E.G'
    incl := E.incl
  }⟩

open IntermediateField in
theorem tb_indep [IsAlgClosed k]
    {L D : Type} [Field L] [Field D] [CharZero D]
    [Algebra k L] [Algebra k D] [Algebra L D] [IsScalarTower k L D]
    (f : G →ₐ[k] D) {t : σ → G} (ht : IsTranscendenceBasis k t)
    (hai : AlgebraicIndependent L (f ∘ t))
    {ι : Type} {x : ι → G} (hx : LinearIndependent k x) :
    LinearIndependent L (f ∘ x) := by
  let g := IsScalarTower.toAlgHom k L D
  have hai' : AlgebraicIndependent g.fieldRange (f ∘ t) := by
    let := g.equivFieldRange.symm.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower g.fieldRange L D := IsScalarTower.of_algebraMap_eq fun y =>
      (congrArg Subtype.val (g.equivFieldRange.apply_symm_apply y)).symm
    exact hai.restrictScalars (algebraMap g.fieldRange L).injective
  have had : f.fieldRange.AlgebraicDisjoint g.fieldRange := by
    apply AlgebraicDisjoint.of_ai hai'
    rw [Set.range_comp, ← adjoin_map]
    rintro _ ⟨y, rfl⟩
    exact map_acl_le f (adjoin k (Set.range t)) ⟨y, mem_acl.mpr (ht.isAlgebraic_field.1 y), rfl⟩
  have hld : f.fieldRange.LinearDisjoint L := (linearDisjoint_iff _ _).mpr
    (linearDisjoint_iff'.mp had.linearDisjoint)
  have hx' : LinearIndependent k (f.equivFieldRange ∘ x) :=
    hx.map' f.equivFieldRange.toLinearMap (LinearMap.ker_eq_bot.mpr f.equivFieldRange.injective)
  have h := hld.linearIndependent_left hx'
  exact h

variable {U} {E : ExtensionDatum U G} {t : σ → G}

theorem independent [IsAlgClosed k] (ht : IsTranscendenceBasis k t) (h : Realizes U E t) :
    E.Independent := by
  obtain ⟨ev, hinj, hev⟩ := h
  let := U.incl.toAlgebra
  let := (base U E.G').toAlgebra
  let := ((base U E.G').comp U.incl).toAlgebra
  have : IsScalarTower k Uk (Ultrafield U.u E.G') := IsScalarTower.of_algebraMap_eq' rfl
  have := ultra_charZero (F := E.G') U.u U.p U.large
  let f : G →ₐ[k] Ultrafield U.u E.G' := { E.incl with commutes' := E.commutes }
  have hai : AlgebraicIndependent Uk (E.incl ∘ t) := hev.symm ▸ vars_ai U ev hinj
  intro ι x hx
  exact tb_indep f ht hai hx

theorem incl_eval
    {ev : ∀ i, MvPolynomial σ (U.k' i) →ₐ[U.k' i] (E.G' i)}
    (hev : E.incl ∘ t = vars U ev) (p : MvPolynomial σ k) :
    E.incl (aeval t p) = evU ev (standard σ U.incl p) := by
  let := ((base U E.G').comp U.incl).toAlgebra
  let f : G →ₐ[k] Ultrafield U.u E.G' := { E.incl with commutes' := E.commutes }
  change (f.comp (aeval t)) p =
    ((Ultrafield.map (fun i => (ev i).toRingHom)).comp (standard σ U.incl)) p
  rw [comp_aeval, comp_standard, ← hev]
  rfl

theorem probes [CharZero k] [Algebra.EssFiniteType k G]
    (ht : IsTranscendenceBasis k t) (h : Realizes U E t) :
    HasProbes E := by
  have := charZero_of_injective_algebraMap (algebraMap k G).injective
  have := Module.Finite.finite_basis (OAI.NumberTheory.Transcendence.Fields.kaehlerBasis ht)
  cases nonempty_fintype σ

  let K := IntermediateField.adjoin k (Set.range t)
  have := Algebra.EssFiniteType.of_comp k K G
  have := ht.isAlgebraic_field
  have : Module.Finite K G := Algebra.finite_of_essFiniteType_of_isAlgebraic

  let A := MvPolynomial σ k
  let e : FractionRing A ≃ₐ[k] K := ht.1.aevalEquivField
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom k A (FractionRing A))
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k A K :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let e' : FractionRing A ≃ₐ[A] K := { e with commutes' := fun _ => rfl }
  have := IsFractionRing.of_algEquiv e'
  have hm (p : A) : algebraMap K G (algebraMap A K p) = aeval t p :=
    ht.1.aevalEquivField_algebraMap_apply_coe p

  obtain ⟨ev, hinj, hev⟩ := h
  have hc : Compatible K ev := fun p =>
    (congrArg E.incl (hm p)).trans (incl_eval hev p)
  exact has_probes hc hinj

end Growth

public theorem reductionPrinciple : ReductionPrinciple := by
  intro k _ _ _
  obtain ⟨U⟩ := Growth.datum k
  refine ⟨U, ?_⟩
  intro G _ _ _
  obtain ⟨_, ht⟩ := exists_isTranscendenceBasis k G
  obtain ⟨E, h⟩ := Growth.extension U ht
  exact ⟨E, Growth.independent ht h, Growth.extraction (Growth.probes ht h)⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
