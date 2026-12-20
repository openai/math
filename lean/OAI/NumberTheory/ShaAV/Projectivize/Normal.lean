module

public import OAI.NumberTheory.ShaAV.Projectivize.Specialization
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Normality of the chart local rings

The chart coordinate ring is of finite type, hence its normalization is finite,
so contained in some local ring. Then that local ring is normal by localization,
and likewise all the others by translation.
-/

namespace SAV.Projectivize

open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra in
private lemma normalization_step (A R K : Type*) [CommRing A] [CommRing R] [Field K]
    [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [CharZero A]
    [IsDomain R] [Algebra A R] [Module.Finite A R] [FaithfulSMul A R]
    [Algebra R K] [IsFractionRing R K] [Algebra A K] [IsScalarTower A R K] :
    Module.Finite R (integralClosure R K) := by
  have := FaithfulSMul.trans A R K
  have : Module.IsTorsionFree A R := Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  have : Module.Finite (FractionRing A) K := .of_isLocalization A R A⁰
  have : IsIntegralClosure (integralClosure R K) A K := by
    refine ⟨Subtype.val_injective, ?_⟩
    intro x
    exact ⟨fun h => ⟨⟨x, h.tower_top⟩, rfl⟩, by
      rintro ⟨⟨_, h⟩, rfl⟩; exact isIntegral_trans (A := R) _ h⟩
  have := IsIntegralClosure.finite A (FractionRing A) K (integralClosure R K)
  exact Module.Finite.of_restrictScalars_finite A _ _

private lemma normalization_finite (k R K : Type*) [Field k] [CharZero k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Module.Finite R (integralClosure R K) := by
  obtain ⟨n, f, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin n) k
  letI : Algebra A R := f.toRingHom.toAlgebra
  letI : Algebra A K := ((algebraMap R K).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R K := .of_algebraMap_eq' rfl
  have : Module.Finite A R := hfin
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  exact normalization_step A R K

namespace Chart

open Filter MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] (B : Chart G)

private lemma exists_normal :
    ∃ x, ∀ u : B.K, IsIntegral (B.O x) u → u ∈ B.O x := by
  let R := (aeval (R := ℂ) B.coord).range
  have : Algebra.FiniteType ℂ R :=
    .of_surjective _ (aeval (R := ℂ) B.coord).rangeRestrict_surjective
  have : IsFractionRing R B.K := by
    refine .of_field _ _ fun z => ?_
    obtain ⟨p, q, hq, e⟩ := B.frac z
    exact ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩, (eq_div_iff hq).mpr ((mul_comm ..).trans e)⟩
  have := normalization_finite ℂ R B.K
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := (integralClosure R B.K))
  have h : ∀ᶠ x in B.generic, ∀ i, (f i : B.K) ∈ B.O x :=
    eventually_all.mpr fun i => B.generic_sp _
  obtain ⟨x, hx, h⟩ := (B.generic_U.and h).exists
  let S := B.O x
  have hRS : R ≤ S := by rintro _ ⟨p, rfl⟩; exact (B.sp_coord_poly hx p).mem
  have hnorm (u : B.K) (hu : IsIntegral R u) : u ∈ S := by
    let v : integralClosure R B.K := ⟨u, hu⟩
    have hv : v ∈ Submodule.span R (Set.range f) := hf.symm ▸ Submodule.mem_top
    change (v : B.K) ∈ S
    clear_value v
    induction hv using Submodule.span_induction with
    | mem _ h' => obtain ⟨i, rfl⟩ := h'; exact h i
    | zero => exact S.zero_mem
    | add _ _ _ _ ha hb => exact S.add_mem ha hb
    | smul c _ _ ha => exact S.mul_mem (hRS c.2) ha
  -- S is a localization.
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  have : IsScalarTower R S B.K := .of_algebraMap_eq' rfl
  let M := (IsUnit.submonoid S).comap (algebraMap R S)
  have : IsLocalization M S := by
    refine ⟨⟨fun m => m.2, ?_, ?_⟩⟩
    · intro z
      obtain ⟨p, q, hq, e⟩ := B.frac_local hx z.2
      have t := B.sp_coord_poly hx q
      refine ⟨(⟨_, p, rfl⟩, ⟨⟨_, q, rfl⟩, ?_⟩), Subtype.ext ((mul_comm ..).trans e)⟩
      exact isUnit_iff_exists_inv.mpr
        ⟨⟨_, (t.inv hq).mem⟩, Subtype.ext (mul_inv_cancel₀ (t.ne hq))⟩
    · intro a b e
      have : a = b := Subtype.ext (congrArg (fun z : S => z.1) e)
      exact ⟨1, by rw [this]⟩
  refine ⟨x, fun u (hu : IsIntegral S u) => ?_⟩
  obtain ⟨m, hm⟩ := hu.exists_multiple_integral_of_isLocalization M u
  obtain ⟨s, e⟩ := (IsLocalization.map_units S m).exists_left_inv
  have he : (s : B.K) * (m.val : B.K) = 1 := congrArg Subtype.val e
  have hmem : (s : B.K) * ((m.val : B.K) * u) ∈ S := S.mul_mem s.2 (hnorm _ hm)
  rwa [← mul_assoc, he, one_mul] at hmem

public lemma normal (x : G) (u : B.K) (hu : IsIntegral (B.O x) u) : u ∈ B.O x := by
  obtain ⟨y, hy⟩ := B.exists_normal
  choose T hT using B.exists_translate
  let a := -y + x
  have e : y + a = x := by simp [a]
  let φ : B.K →+* B.K :=
    { toFun := T a
      map_zero' := B.sp_ext (.of_forall fun _ => ⟨_, hT _ _ _ _ .zero, .zero⟩)
      map_one' := B.sp_ext (.of_forall fun _ => ⟨_, hT _ _ _ _ .one, .one⟩)
      map_add' := by
        intro r s
        apply B.sp_ext
        filter_upwards [(B.tendsto_translate a).eventually
          ((B.generic_sp r).and (B.generic_sp s))] with z h
        obtain ⟨⟨_, hr⟩, ⟨_, hs⟩⟩ := h
        exact ⟨_, hT _ _ _ _ (hr.add hs), (hT _ _ _ _ hr).add (hT _ _ _ _ hs)⟩
      map_mul' := by
        intro r s
        apply B.sp_ext
        filter_upwards [(B.tendsto_translate a).eventually
          ((B.generic_sp r).and (B.generic_sp s))] with z h
        obtain ⟨⟨_, hr⟩, ⟨_, hs⟩⟩ := h
        exact ⟨_, hT _ _ _ _ (hr.mul hs), (hT _ _ _ _ hr).mul (hT _ _ _ _ hs)⟩ }
  let ψ : B.O x →+* B.O y :=
    (φ.comp (algebraMap (B.O x) B.K)).codRestrict (B.O y) (by
      intro r
      obtain ⟨t, ht⟩ := r.2
      exact (hT a _ y t (by rw [e]; exact ht)).mem)
  obtain ⟨t, ht⟩ := hy (φ u) (hu.map_of_comp_eq ψ φ rfl)
  have e' : x + -a = y := by rw [← e, add_neg_cancel_right]
  have inv : u = T (-a) (φ u) := by
    apply B.sp_ext
    filter_upwards [B.generic_sp u] with z h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, hw, hT _ _ _ _ (hT a _ _ _ (by simpa only [neg_add_cancel_right]))⟩
  rw [inv]
  exact (hT _ _ _ t (e'.symm ▸ ht)).mem

end Chart

end SAV.Projectivize
