module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Valuation.ValuationRing
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Scale.Spreading
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformVFinite
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Etale.Locus
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Rescaling an étale neighborhood over a rank one valuation ring

Suppose a fractional-line étale chart has zero fiber a single rational point.
After suitable rescaling it admits an étale model.
Use the principal-fiber spreading lemma from manuscript 6, then take a further
dilatation to ensure special fiber unramified. For étaleness, use étale normality
as in manuscript 4.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MarkedPoints.Rescale

/-! ### Étaleness test

Image-of-étale lemma adapted here from Four/Moment/EtContained (`support`,
`etale_of_surj`) to a non-Noetherian base. Apply even to unramified algebras,
using the standard-étale local envelopes.
-/

section Etale

open Algebra
open scoped TensorProduct

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

variable [IsDomain R] [IsIntegrallyClosed R] [Etale R A]

-- As in Shared.SmoothNormal.normal_localized_etale.
open Polynomial in
private theorem support (x : A) :
    ∃ s : A, s * x = x ∧ ∃ r : R, r ≠ 0 ∧ x ∣ r • s := by
  let K := FractionRing R
  let T := A ⊗[R] K
  let j := algebraMap A T
  have := Shared.isIntegrallyClosedIn_baseChange_of_smooth R A K
  have inj : Function.Injective j := IsIntegralClosure.algebraMap_injective A A T

  obtain ⟨I,_,L,_,_,e,_⟩ := (FormallyEtale.iff_exists_algEquiv_prod K (K ⊗[R] A)).mp
    (by infer_instance)
  let f := (Algebra.TensorProduct.comm R A K).toRingEquiv.trans e.toRingEquiv
  obtain ⟨y, hy⟩ : ∃ y : T, j x * y * j x = j x := by
    refine ⟨f.symm (fun i => (f (j x) i)⁻¹), f.injective ?_⟩
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply]
    exact funext fun i => mul_inv_mul_cancel _
  have hi : j x * y * (j x * y) = j x * y := by rw [← mul_assoc, hy]
  have hm : IsIntegral A (j x * y) := by
    refine ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C _), ?_⟩
    simp [mul_sub, hi]
  obtain ⟨s, hs⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hm
  change j s = _ at hs
  refine ⟨s, inj (by rw [map_mul, hs, hy]), ?_⟩

  obtain ⟨⟨a, ⟨_, r, hr, rfl⟩⟩, ha⟩ :=
    IsLocalization.surj (algebraMapSubmonoid A (nonZeroDivisors R)) y
  change y * j (algebraMap R A r) = j a at ha
  refine ⟨r, nonZeroDivisors.ne_zero hr, a, inj ?_⟩
  rw [Algebra.smul_def, map_mul, map_mul, hs, ← ha, mul_comm (j (algebraMap R A r)),
    mul_assoc]

theorem etale_of_surj [Module.IsTorsionFree R B] [FinitePresentation R B]
    (f : A →ₐ[R] B) (hf : Function.Surjective f) : Etale R B := by
  let := f.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  have : FormallyEtale A B := by
    refine (FormallyEtale.iff_of_surjective (R := A) (S := B) hf).mpr ?_
    change RingHom.ker f * RingHom.ker f = RingHom.ker f
    refine le_antisymm Ideal.mul_le_left ?_
    intro x hx
    obtain ⟨s, hs, r, hr, a, e⟩ := support (R := R) x
    rw [← hs]
    refine Ideal.mul_mem_mul ?_ hx
    change f x = 0 at hx
    change f s = 0
    refine (smul_eq_zero.mp (show r • f s = 0 by rw [← map_smul, e, map_mul, hx, zero_mul])).resolve_left hr
  have := FormallyEtale.comp R A B
  exact {}

public theorem etale_of_unramified [FinitePresentation R B]
    [FormallyUnramified R B] [Module.IsTorsionFree R B] : Etale R B := by
  rw [← etaleLocus_eq_univ_iff_etale, Set.eq_univ_iff_forall]
  intro q
  obtain ⟨x,hx,H,u,hu⟩ :=
    IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) q.asIdeal
  have : FinitePresentation R (Localization.Away x) := .trans R B _
  have : Module.IsTorsionFree R (Localization.Away x) := .trans B
  exact basicOpen_subset_etaleLocus_iff_etale.mpr (etale_of_surj u hu) hx

end Etale

open Polynomial Function CategoryTheory

section Special

open Algebra KaehlerDifferential

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

lemma unramified [FiniteType R B] {L : Type} [CommRing L] [Algebra B L]
    [Algebra R L] [IsScalarTower R B L] [FormallyUnramified R L]
    (p : R) [IsLocalization.Away (algebraMap R B p) L]
    (h : ∀ b : B, ∃ r, algebraMap R B p ∣ b - algebraMap R B r) :
    FormallyUnramified R B := by
  let q := algebraMap R B p
  let mul := LinearMap.lsmul B Ω[B⁄R] q
  have su : Surjective mul := by
    rw [← LinearMap.range_eq_top]
    refine top_unique ?_
    rw [← span_range_derivation, Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    obtain ⟨r,c,e⟩ := h b
    refine ⟨D R B c, ?_⟩
    change q • D R B c = _
    rw [sub_eq_iff_eq_add.mp e]
    simp [q]
  have inj : IsSMulRegular Ω[B⁄R] q :=
    OrzechProperty.injective_of_surjective_endomorphism mul su
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨⟨_,n,rfl⟩,e⟩ := IsLocalizedModule.exists_of_eq (S := .powers q)
    (f := KaehlerDifferential.map R R B L) (x₁ := a) (x₂ := b) (Subsingleton.elim ..)
  exact inj.pow n e

end Special

variable {R K U : Type} [CommRing R] [Field K] [CommRing U]
  [Algebra R K] [Algebra K U]

def dil (k : K) := eval₂RingHom (C : K →+* K[X]) (C k * X)

lemma dil_inv {a b : K} (h : a*b = 1) : LeftInverse (dil b) (dil a) := by
  have e : (dil b).comp (dil a) = RingHom.id _ := by
    ext
    · simp [dil]
    · simp [dil, ← mul_assoc, ← C_mul, h]
  exact RingHom.congr_fun e

section
variable [Algebra R U] [IsScalarTower R K U]

attribute [local instance] Polynomial.algebra
lemma over_poly (p : R) [IsLocalization.Away p K]
    {t : U} (ht : (eval₂RingHom (algebraMap K U) t).Etale)
    {d : K} (hd : d ≠ 0) {x : U} (hx : algebraMap K U d * x = t) :
    (eval₂RingHom (algebraMap R U) x).Etale := by
  let j := eval₂RingHom (algebraMap K U) t
  let D := algebraMap R[X] K[X]
  have : IsLocalization.Away (C p) K[X] := by
    simpa using Polynomial.isLocalization (.powers p) K
  have et : D.Etale := RingHom.etale_algebraMap.mpr (.of_isLocalizationAway (C p))
  have bi : (dil d⁻¹).Etale := .of_bijective ⟨(dil_inv (inv_mul_cancel₀ hd)).injective,
    (dil_inv (mul_inv_cancel₀ hd)).surjective⟩
  have e : (j.comp (dil d⁻¹)).comp D = eval₂RingHom (algebraMap R U) x := by
    ext
    · simp [D,dil,j,IsScalarTower.algebraMap_apply R K U]
    · simp [D,dil,j,← hx,← mul_assoc,← map_mul,hd]
  rw [← e]
  exact RingHom.Etale.stableUnderComposition _ _ et
    (RingHom.Etale.stableUnderComposition _ _ bi ht)

end

section Lattice
variable [IsDomain R] [ValuationRing R] [Algebra R U]

lemma final_etale (p : R) (L : Subalgebra R U)
    [Algebra.FiniteType R L]
    [IsLocalization.Away (algebraMap R L p) U] (x : L)
    (generic : (eval₂RingHom (algebraMap R U) x.val).Etale)
    (special : ∀ b : L, ∃ g : R[X],
      algebraMap R L p ∣ b - eval₂ (algebraMap R L) x g) :
    (eval₂RingHom (algebraMap R L) x).Etale := by
  let := (eval₂RingHom (algebraMap R L) x).toAlgebra
  let i := algebraMap R[X] L
  have ci (r : R) : i (C r) = algebraMap R L r := eval₂_C ..
  have : IsScalarTower R R[X] L := .of_algebraMap_eq fun r => (ci r).symm
  let := ((algebraMap L U).comp i).toAlgebra
  have : IsScalarTower R[X] L U := .of_algebraMap_eq' rfl
  have et : Algebra.Etale R[X] U := by
    refine RingHom.etale_algebraMap.mp ?_
    rw [show algebraMap R[X] U = eval₂RingHom (algebraMap R U) x.val from ?_]
    · exact generic
    refine RingHom.ext fun a => ?_
    change algebraMap L U (eval₂ _ _ _) = eval₂ _ _ _
    rw [hom_eval₂, ← IsScalarTower.algebraMap_eq]
    rfl
  have : Module.IsTorsionFree R[X] L :=
    Subtype.val_injective.moduleIsTorsionFree _ (by intros; rfl)
  have : Module.IsTorsionFree R L := .trans R[X]
  have : Algebra.FinitePresentation R L :=
    RingHom.finitePresentation_algebraMap.mp (MumfordTate.JLift.Uniform.V.finitePresentation _
      (RingHom.finiteType_algebraMap.mpr inferInstance) (fun r hr b e =>
        smul_right_injective _ hr (by dsimp only; rw [Algebra.smul_def,e,smul_zero])))
  have : Algebra.FinitePresentation R[X] L := .of_restrict_scalars_finitePresentation R _ _
  have : IsLocalization.Away (algebraMap R[X] L (C p)) U := by rw [ci]; infer_instance
  have : Algebra.FormallyUnramified R[X] L :=
    unramified (L := U) (C p) (by rw [ci]; exact special)
  have : Algebra.Smooth R R[X] := {}
  have := Shared.isIntegrallyClosed_of_smooth R R[X]
  exact RingHom.etale_algebraMap.mpr etale_of_unramified

end Lattice

open CommRingCat (ofHom)

section
variable [Algebra R U] [IsScalarTower R K U]

lemma gen_iff {B : Type} [CommRing B] [Algebra R B] [Algebra B U] [IsScalarTower R B U]
    (p : R) [IsLocalization.Away p K] :
    IsLocalization.Away (algebraMap R B p) U ↔
      IsPushout (ofHom (algebraMap R K)) (ofHom (algebraMap R B))
        (ofHom (algebraMap K U)) (ofHom (algebraMap B U)) := by
  rw [CommRingCat.isPushout_iff_isPushout, Algebra.IsPushout.comm,
    ← Algebra.isLocalization_iff_isPushout (.powers p)]
  simp [Algebra.algebraMapSubmonoid, IsLocalization.Away]

end

public structure Model (R : Type) [CommRing R] [Algebra R K]
    (b : U →ₐ[K] K) (t : U) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  i : A →+* U
  gen : IsPushout (ofHom (algebraMap R K)) (ofHom (algebraMap R A))
    (ofHom (algebraMap K U)) (ofHom i)
  l : A →ₐ[R] R
  point (a : A) : algebraMap R K (l a) = b (i a)
  x : A
  zero : l x = 0
  chart : (eval₂RingHom (algebraMap R A) x).Etale
  d : K
  nonzero : d ≠ 0
  scale : algebraMap K U d * i x = t

attribute [instance] Model.ring Model.alg

open FinitePlaces.TestCharts.Scale

public theorem model [IsDomain R] [ValuationRing R] [Algebra.FiniteType K U]
    (p : R) (hp : p ≠ 0) [IsLocalization.Away p K]
    (b : U →ₐ[K] K) (t : U)
    (chart : (eval₂RingHom (algebraMap K U) t).Etale)
    (zero : b t = 0)
    (ker : ∀ a, b a = 0 → t ∣ a) :
    Nonempty (Model R b t) := by
  obtain ⟨M⟩ := Dilate.exists_model (.powers p) b t zero ker
  let := ((algebraMap K U).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K U := .of_algebraMap_eq' rfl
  let := M.f.toAlgebra
  have : IsScalarTower R M.B U :=
    .of_algebraMap_eq fun r => ConcreteCategory.congr_hom M.po.w r
  have : IsLocalization.Away (algebraMap R M.B p) U := (gen_iff p).mpr M.po
  have up : IsUnit (algebraMap R K p) := IsLocalization.Away.algebraMap_isUnit p
  have up' : IsUnit (algebraMap R U p) := up.map (algebraMap K U)
  obtain ⟨y,ey⟩ := up'.dvd (a := M.f M.h)
  let d := algebraMap R K M.d * algebraMap R K p
  have hd : d ≠ 0 := ((IsLocalization.map_units K M.d).mul up).ne_zero
  have scale : algebraMap K U d * y = t := by
    rw [show d = _ from rfl, map_mul, mul_assoc, ← IsScalarTower.algebraMap_apply R K U p, ← ey]
    exact M.relation
  have hy : b y = 0 := by
    rw [← scale, map_mul, b.commutes] at zero
    exact (mul_eq_zero.mp zero).resolve_left hd
  -- Lattice generated by B and y.
  let F := (aeval y : M.B[X] →ₐ[M.B] U).restrictScalars R
  let L := F.range
  let s : M.B[X] →ₐ[R] L := F.rangeRestrict
  have su : Surjective s := F.rangeRestrict_surjective
  let j : M.B →+* L := s.toRingHom.comp C
  let x : L := s X
  have ex : x.val = y := aeval_X _
  have ej (a : M.B) : (j a).val = algebraMap M.B U a := aeval_C ..
  have : Algebra.FiniteType R M.B := M.ft
  have : Algebra.FiniteType R L := .of_surjective s su
  have : IsLocalization.Away (algebraMap R L p) U := by
    refine .mk _ up' (fun a => ?_) (fun _ _ e => ⟨0, congrArg _ (Subtype.ext e)⟩)
    obtain ⟨n,c,e⟩ := IsLocalization.Away.surj (algebraMap R M.B p) a
    rw [← IsScalarTower.algebraMap_apply] at e
    exact ⟨n,j c,e.trans (ej c).symm⟩

  -- Lift the marked point.
  have inj := IsLocalization.injective K (M := .powers p)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hp))
  let q := eval₂AlgHom M.pi 0 (fun _ => .all ..)
  have atzero (g : M.B[X]) : algebraMap R K (q g) = b (s g).val := by
    change algebraMap R K (eval₂ M.pi.toRingHom 0 _) =
      b.toRingHom (eval₂ M.f y _)
    rw [hom_eval₂ g M.f, show b.toRingHom y = 0 from hy,
      eval₂_at_zero, eval₂_at_zero]
    exact M.comm _
  let l := s.liftOfSurjective su q (by
    intro g hg
    change s g = 0 at hg
    exact inj (show algebraMap R K (q g) = _ by rw [atzero,hg]; simp))
  have point (a : L) : algebraMap R K (l a) = b a.val := by
    obtain ⟨g,rfl⟩ := su a
    rw [show l = _ from rfl, AlgHom.liftOfSurjective_apply, atzero]

  refine ⟨{
    A := L
    i := algebraMap L U
    gen := (gen_iff p).mp inferInstance
    l := l
    point := point
    x := x
    zero := inj (by rw [point, ex, hy, map_zero])
    chart := final_etale p L x
      (over_poly p chart hd (by rw [ex]; exact scale)) ?_
    d := d
    nonzero := hd
    scale := (congrArg (algebraMap K U d * ·) ex).trans scale
  }⟩

  -- Mod p the lattice is generated by x: B maps to scalars.
  rintro a
  obtain ⟨g,rfl⟩ := su a
  induction g using Polynomial.induction_on with
  | C c =>
    refine ⟨C (M.pi c), ?_⟩
    rw [eval₂_C]
    have ec : j (algebraMap R M.B (M.pi c)) = algebraMap R L (M.pi c) :=
      Subtype.ext ((ej _).trans (IsScalarTower.algebraMap_apply R M.B U _).symm)
    have eh : j M.h = algebraMap R L p * x :=
      Subtype.ext ((ej _).trans (show _ = algebraMap R U p * x.val by rw [ex]; exact ey))
    rw [← ec]
    change _ ∣ j c - _
    rw [← map_sub]
    refine dvd_trans (b := j M.h) (by rw [eh]; exact dvd_mul_right ..)
      (map_dvd j (M.kernel _ (by simp)))
  | add g h ih jh =>
    obtain ⟨g',hg⟩ := ih
    obtain ⟨h',hh⟩ := jh
    refine ⟨g'+h',?_⟩
    rw [map_add, eval₂_add, add_sub_add_comm]
    exact dvd_add hg hh
  | monomial c n ih =>
    obtain ⟨g',hg⟩ := ih
    refine ⟨g' * X, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, eval₂_mul, eval₂_X, show s X = x from rfl,
      ← sub_mul]
    exact dvd_mul_of_dvd_left hg _

end OAI.NumberTheory.Transcendence.PeriodRelations.MarkedPoints.Rescale
