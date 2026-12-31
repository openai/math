module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Algebra.Polynomial.Lifts
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt.Horrocks
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Quillen–Suslin over a PID

For parametrizing towers of projective bundles by polynomial maps in P4.
See `quilt_mv`, `QuiltRing.free`.

Induction on variables, inverting monics in one variable (again a PID, by
showing prime ideals principal). Thus projective modules are free off a monic;
apply `monic_trivial`, based on Horrocks and patching.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private lemma principal_local [UniqueFactorizationMonoid R] (M : Submonoid R)
    (S : Type) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    [Algebra R S] [IsLocalization M S]
    (inj : Function.Injective (algebraMap R S))
    (I : Ideal R) (p : I.IsPrime) (d : Disjoint (M : Set R) I) :
    I.IsPrincipal := by
  by_cases h : I = ⊥
  · subst I; infer_instance
  obtain ⟨x,hx,px⟩ := p.exists_mem_prime_of_ne_bot h
  refine ⟨x, ?_⟩
  let J := Ideal.span ({x} : Set R)
  have incl : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have q : J.IsPrime := (Ideal.span_singleton_prime px.ne_zero).mpr px
  have dj : Disjoint (M : Set R) J := d.mono_right incl
  change I = J
  have := IsLocalization.isPrime_of_isPrime_disjoint M S J q dj
  have pp := IsLocalization.isPrime_of_isPrime_disjoint M S I p d
  have nz : J.map (algebraMap R S) ≠ ⊥ := by
    intro e
    have xm : algebraMap R S x ∈ J.map (algebraMap R S) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self x)
    rw [e] at xm
    exact px.ne_zero (inj (by rw [map_zero]; exact xm))
  have eq := (IsPrime.to_maximal_ideal nz).eq_of_le pp.ne_top (Ideal.map_mono incl)
  rw [← IsLocalization.under_map_of_isPrime_disjoint M S q dj, eq,
    IsLocalization.under_map_of_isPrime_disjoint M S p d]

open Polynomial
variable [IsPrincipalIdealRing R]

open scoped nonZeroDivisors

attribute [local instance] Polynomial.algebra in
private lemma contraction (P : Ideal R[X]) (h : P.IsPrime)
    (d : ∀ q ∈ P, ¬ q.Monic) : P.IsPrincipal := by
  let m := P.comap C
  have i : m.map C ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
  by_cases hm : m = ⊥
  · have := Polynomial.isLocalization R⁰ (FractionRing R)
    refine principal_local (R⁰.map C) (FractionRing R)[X]
      (map_injective _ (IsFractionRing.injective R _)) P h (Set.disjoint_left.mpr ?_)
    rintro _ ⟨a,ha,rfl⟩ hp
    have : a ∈ m := hp
    rw [hm] at this
    exact nonZeroDivisors.ne_zero ha this
  have : m.IsPrime := Ideal.comap_isPrime C P
  have := IsPrime.to_maximal_ideal hm
  let := Ideal.Quotient.field m
  let φ := Ideal.Quotient.mk m
  have ker : RingHom.ker (mapRingHom φ) = m.map C := by
    rw [Polynomial.ker_mapRingHom]
    simp [φ]
  suffices j : P ≤ RingHom.ker (mapRingHom φ) by
    rw [ker] at j
    rw [le_antisymm j i]
    exact Submodule.IsPrincipal.map_ringHom C inferInstance
  intro q hq
  rw [RingHom.mem_ker]
  change q.map φ = 0
  by_contra nz
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective ((q.map φ).leadingCoeff⁻¹)

  have t : ((q*C a).map φ).Monic := by
    rw [Polynomial.map_mul, map_C, ha]
    exact monic_mul_leadingCoeff_inv nz
  obtain ⟨g,hg,_,mg⟩ := lifts_and_degree_eq_and_monic ⟨_,rfl⟩ t
  refine d g (P.sub_mem_iff_left (P.mul_mem_right (C a) hq) |>.mp (i ?_)) mg
  rw [← ker, RingHom.mem_ker, _root_.map_sub]; exact sub_eq_zero.mpr hg

def monics (R : Type) [CommRing R] : Submonoid R[X] where
  carrier := {p | p.Monic}
  one_mem' := monic_one
  mul_mem' := Monic.mul

lemma monics_principal (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    IsPrincipalIdealRing (Localization (monics R)) := by
  refine IsPrincipalIdealRing.of_prime fun P h => ?_
  rw [← IsLocalization.map_under (monics R) _ P]
  apply Submodule.IsPrincipal.map_ringHom
  refine contraction _ (by infer_instance) fun q hq mq => ?_
  have := IsLocalization.map_units (Localization (monics R)) (⟨q,mq⟩ : monics R)
  exact h.ne_top (P.eq_top_of_isUnit_mem hq this)

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt

open Matrix
variable {R : Type} [CommRing R]

lemma base_pid [IsDomain R] [IsPrincipalIdealRing R] : QuiltRing R := by
  classical
  intro I _ E ee
  let g := E.toLin'
  have gg : g ∘ₗ g = g := by rw [← Matrix.toLin'_mul, ee]
  let J := LinearMap.range g
  let w := (Module.finBasis R J).equivFun
  let s := J.subtype ∘ₗ w.symm.toLinearMap
  let p := w.toLinearMap ∘ₗ g.rangeRestrict
  have sp : s ∘ₗ p = g :=
    LinearMap.ext fun x => congrArg Subtype.val (w.symm_apply_apply (g.rangeRestrict x))
  have ps : p ∘ₗ s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := (w.symm x).property
    change w (g.rangeRestrict (w.symm x).val) = x
    have t : g.rangeRestrict (w.symm x).val = w.symm x := by
      apply Subtype.ext
      rw [← hy]
      exact DFunLike.congr_fun gg y
    rw [t, w.apply_symm_apply]
  exact ⟨_, LinearMap.toMatrix' s, LinearMap.toMatrix' p, by
    rw [← LinearMap.toMatrix'_comp, sp, one_smul]; exact LinearMap.toMatrix'_toLin' E,
    by rw [← LinearMap.toMatrix'_comp, ps, LinearMap.toMatrix'_id, one_smul]⟩


lemma QuiltRing.free (base : QuiltRing R) (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : Module.Free R M := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s,ps⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨r,U,V,a,b⟩ := base (LinearMap.toMatrix' (s ∘ₗ p)) (by
    rw [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc p, ps,
      LinearMap.id_comp])
  rw [one_smul] at a b
  have uv : U.toLin' ∘ₗ V.toLin' = s ∘ₗ p := by rw [← toLin'_mul,a,toLin'_toMatrix']
  have vu : V.toLin' ∘ₗ U.toLin' = LinearMap.id := by rw [← toLin'_mul,b,toLin'_one]
  apply Module.Free.of_equiv (LinearEquiv.ofLinearMap (p ∘ₗ U.toLin') (V.toLin' ∘ₗ s) ?_ ?_)
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc s, uv, LinearMap.comp_assoc s,
      ps, LinearMap.comp_id, ps]
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc U.toLin', ← uv, LinearMap.comp_assoc U.toLin',
      vu, LinearMap.comp_id, vu]

open Polynomial
variable {σ : Type}

private def swivel : MvPolynomial σ R[X] ≃+* (MvPolynomial σ R)[X] :=
  ((MvPolynomial.optionEquivRight R σ).symm.trans (MvPolynomial.optionEquivLeft R σ)).toRingEquiv

private lemma swivel_poly (p : R[X]) :
    swivel (MvPolynomial.C p) = p.map (MvPolynomial.C (σ := σ)) := by
  have e : swivel.toRingHom.comp MvPolynomial.C = mapRingHom (MvPolynomial.C (R := R) (σ := σ)) := by
    let l := MvPolynomial.optionEquivLeft R σ
    let r := MvPolynomial.optionEquivRight R σ
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change l (r.symm (MvPolynomial.C (C a))) = (C a).map _
      dsimp [l,r]
      rw [← MvPolynomial.optionEquivRight_C, AlgEquiv.symm_apply_apply,
        MvPolynomial.optionEquivLeft_C, map_C]
    · change l (r.symm (MvPolynomial.C X)) = X.map _
      dsimp [l,r]
      rw [← MvPolynomial.optionEquivRight_X_none, AlgEquiv.symm_apply_apply,
        MvPolynomial.optionEquivLeft_X_none, map_X]
  exact DFunLike.congr_fun e p

attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma localized {S : Type} [CommRing S] (M : Submonoid R) [Algebra R S]
    [IsLocalization M S] (inj : Function.Injective (algebraMap R S))
    (h : QuiltRing (MvPolynomial σ S)) {I : Type} [Fintype I]
    (E : Matrix I I (MvPolynomial σ R)) (ee : E * E = E) :
    ∃ s ∈ M, ∃ r, Framed E (MvPolynomial.C s) r := by
  obtain ⟨⟨_,s,hs,rfl⟩,r,fr⟩ := spread (M.map MvPolynomial.C)
    (S := MvPolynomial σ S) (MvPolynomial.map_injective _ inj)
    (h _ (idempotent_map _ ee))
  exact ⟨s,hs,r,fr⟩

private lemma mv_fin (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) : QuiltRing (MvPolynomial (Fin n) R) := by
  induction n generalizing R with
  | zero => exact QuiltRing.equiv (MvPolynomial.isEmptyRingEquiv ..) base_pid
  | succ n ih =>
    apply QuiltRing.equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv
    intro I _ E ee
    let S := Localization (monics R)
    have l : monics R ≤ nonZeroDivisors R[X] := fun p h =>
      mem_nonZeroDivisors_of_ne_zero (Monic.ne_zero h)
    have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S l
    have : IsPrincipalIdealRing S := monics_principal R
    obtain ⟨s,ms,r,fr⟩ := localized (monics R) (IsLocalization.injective S l)
      (ih S) _ (idempotent_map swivel.symm.toRingHom ee)
    refine monic_trivial (ih R) ee (Monic.map MvPolynomial.C ms) (r := r) ?_
    rw [← swivel_poly]
    have ef := fr.map swivel.toRingHom
    rwa [show ((E.map _).map _) = E by ext i j : 1; exact swivel.apply_symm_apply _] at ef

lemma quilt_mv (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (σ : Type) [Finite σ] : QuiltRing (MvPolynomial σ R) := by
  cases nonempty_fintype σ
  exact QuiltRing.equiv (MvPolynomial.renameEquiv R (Fintype.equivFin σ)).toRingEquiv (mv_fin ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Quilt
