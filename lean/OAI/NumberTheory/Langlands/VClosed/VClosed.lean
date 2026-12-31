module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Valuation rings with algebraically closed fraction field -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Valuation ring with algebraically closed fraction field. -/
structure VClosed (R : Type*) [CommRing R] : Prop where
  [domain : IsDomain R]
  [valuation : ValuationRing R]
  [algClosed : IsAlgClosed (FractionRing R)]

namespace VClosed

universe u
variable {R : Type u} [CommRing R]

lemma isLocal (h : VClosed R) : IsLocalRing R := by
  have := h.domain
  have := h.valuation
  infer_instance

lemma of_frac [IsDomain R] [ValuationRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosed K] : VClosed R where
  algClosed := IsAlgClosed.of_ringEquiv K _
    (IsFractionRing.ringEquivOfRingEquiv (RingEquiv.refl R))

lemma field (K : Type u) [Field K] [IsAlgClosed K] : VClosed K :=
  of_frac K

lemma equiv (h : VClosed R) {S : Type u} [CommRing S] (e : R ≃+* S) : VClosed S := by
  have := h.domain
  have := h.valuation
  have := h.algClosed
  have : IsDomain S := Function.Injective.isDomain e.symm e.symm.injective
  have : PreValuationRing S :=
    Function.Surjective.preValuationRing (e : R →+* S).toMulHom e.surjective
  exact {
    valuation := {}
    algClosed := IsAlgClosed.of_ringEquiv (FractionRing R) _
      (IsFractionRing.ringEquivOfRingEquiv e) }

end VClosed
end OAI.NumberTheory.Langlands

/-! # Residue field of VClosed -/

namespace OAI.NumberTheory.Langlands.VClosed

open Polynomial IsLocalRing

variable {R : Type*} [CommRing R]

lemma root (h : VClosed R) (p : Polynomial R) (hp : p.Monic) (hd : p.degree ≠ 0) :
    ∃ x, p.eval x = 0 := by
  have := h.domain
  have := h.valuation
  have := h.algClosed
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (algebraMap R (FractionRing R)))
    (by rwa [hp.degree_map])
  have hint : IsIntegral R x := ⟨p, hp, by rw [eval₂_eq_eval_map]; exact hx⟩
  obtain ⟨a, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := R)).mp hint
  refine ⟨a, IsFractionRing.injective R (FractionRing R) ?_⟩
  rwa [map_zero, ← eval_map_apply]

lemma field_quotient {k : Type*} [Field k] (h : VClosed R)
    (f : R →+* k) (hf : Function.Surjective f) : IsAlgClosed k := by
  apply IsAlgClosed.of_exists_root
  intro p hp hd
  obtain ⟨q, rfl, he, hq⟩ := lifts_and_degree_eq_and_monic
    (f := f) (map_surjective f hf p) hp
  obtain ⟨x, hx⟩ := h.root q hq (by rw [he]; exact hd.degree_pos.ne')
  exact ⟨f x, by rw [eval_map_apply, hx, map_zero]⟩

lemma perfect (h : VClosed R) (p : ℕ) [Fact p.Prime] [CharP R p] : PerfectRing R p := by
  have := h.domain
  refine PerfectRing.ofSurjective R p fun x => ?_
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨y, hy⟩ := h.root _ (monic_X_pow_sub_C x hp.ne') (by rw [degree_X_pow_sub_C hp]; positivity)
  exact ⟨y, sub_eq_zero.mp (by simpa [frobenius_def] using hy)⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra k R]

private lemma section_alg [Algebra.IsAlgebraic k K] (h : VClosed R) (f : R →ₐ[k] K) :
    ∃ g : K →ₐ[k] R, ∀ x, f (g x) = x := by
  have := h.domain
  have := h.valuation
  have := h.algClosed
  let a : K →ₐ[k] FractionRing R := IsAlgClosed.lift
  have ha (x) : ∃ y, algebraMap R (FractionRing R) y = a x := by
    have hint : IsIntegral k (a x) := (Algebra.IsIntegral.isIntegral x).map a
    exact (IsIntegralClosure.isIntegral_iff (A := R)).mp (hint.tower_top (A := R))
  choose b hb using ha
  have inj := IsFractionRing.injective R (FractionRing R)
  let b' : K →ₐ[k] R := {
    toFun := b
    map_add' x y := inj (by rw [hb, map_add, map_add, hb, hb])
    map_mul' x y := inj (by rw [hb, map_mul, map_mul, hb, hb])
    map_zero' := inj (by rw [hb, map_zero, map_zero])
    map_one' := inj (by rw [hb, map_one, map_one])
    commutes' x := inj (by rw [hb, a.commutes, IsScalarTower.algebraMap_eq k R]; rfl) }
  let e := AlgEquiv.ofBijective (f.comp b') (Algebra.IsAlgebraic.algHom_bijective _)
  exact ⟨b'.comp e.symm.toAlgHom, e.apply_symm_apply⟩

open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin

private lemma transcendence_lift (f : R →ₐ[k] K) (surj : Function.Surjective f) [IsLocalHom f]
    {ι : Type*} {x : ι → K} (hx : AlgebraicIndependent k x) :
    ∃ g : IntermediateField.adjoin k (Set.range x) →ₐ[k] R, ∀ a, f (g a) = a := by
  choose y hy using fun i => surj (x i)
  let B := Algebra.adjoin k (Set.range x)
  let a : B →ₐ[k] R := (MvPolynomial.aeval y).comp hx.aevalEquiv.symm.toAlgHom
  have ha (t) : f (a t) = t := by
    change f ((MvPolynomial.aeval y) _) = _
    have e : (fun i => f (y i)) = x := funext hy
    rw [MvPolynomial.comp_aeval_apply, e]
    exact congrArg Subtype.val (hx.aevalEquiv.apply_symm_apply _)
  have hu (t : B⁰) : IsUnit (a t) := by
    rw [← isUnit_map_iff f, ha]
    exact isUnit_iff_ne_zero.mpr (fun h => nonZeroDivisors.coe_ne_zero t (Subtype.ext h))
  refine ⟨IsLocalization.liftAlgHom hu, ?_⟩
  let F := IntermediateField.adjoin k (Set.range x)
  have he : f.comp (IsLocalization.liftAlgHom hu) = F.val := by
    apply IsLocalization.algHom_ext B⁰
    ext z
    change f (IsLocalization.liftAlgHom hu (algebraMap B F z)) = ↑z
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    exact ha z
  exact fun x => DFunLike.congr_fun he _

lemma residue_section (h : VClosed R) (f : R →ₐ[k] K) (surj : Function.Surjective f)
    [IsLocalHom f] : ∃ g : K →ₐ[k] R, ∀ x, f (g x) = x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  obtain ⟨a, ha⟩ := transcendence_lift f surj hs.1
  let F := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  let : Algebra F R := a.toAlgebra
  have : IsScalarTower k F R := .of_algebraMap_eq fun x => (a.commutes x).symm
  have : Algebra.IsAlgebraic F K := hs.isAlgebraic_field
  obtain ⟨g, hg⟩ := section_alg h (show R →ₐ[F] K from { f with commutes' := ha })
  exact ⟨g.restrictScalars k, hg⟩

end OAI.NumberTheory.Langlands.VClosed
