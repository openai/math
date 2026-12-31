module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.NumberInput
import Mathlib.NumberTheory.NumberField.Units.Basic
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rational
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Unramified radicals and a unit argument
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.NumberField _root_.Filter IsDedekindDomain
open scoped ComplexConjugate

/-- Measure the absolute value at each place above `v` using the chosen localization,
transforming by a Galois element. -/
lemma measure (E : IntermediateField ℚ (AlgClosure ℚ)) [NumberField E]
    (v : FinPlace ℚ) (w : FinPlace E) (hp : w.p = v.p) :
    ∃ g : AbsGal ℚ, ∀ x : E, ‖v.loc.bar (g x)‖ = w.toPlace.abv x := by
  let : Fact (w.p.val = v.p.val) := ⟨by rw [hp]⟩
  have : NormSMulClass ℚ_[v.p.val] (AlgClosure v.Comp) := by
    constructor
    intro x y
    rw [← IsScalarTower.algebraMap_smul v.Comp x y, norm_smul, norm_algebraMap']
  let f : w.Comp →ₐ[ℚ_[v.p.val]] AlgClosure v.Comp := IsAlgClosed.lift
  let f' := f.toRingHom.comp (algebraMap E _)
  let := f'.toAlgebra
  let b : AlgClosure ℚ →ₐ[E] AlgClosure v.Comp := IsAlgClosed.lift
  let c : ClosureHom ℚ v.Comp := ⟨algebraMap .., b.toRingHom, by intro; simp⟩
  obtain ⟨g,h⟩ := v.loc.exists_auto c rfl
  refine ⟨g, fun x => ?_⟩
  change ‖(v.loc.comp (.auto g)).bar x‖ = _
  rw [h]
  change ‖b (algebraMap E _ x)‖ = _
  rw [b.commutes]
  change ‖f (algebraMap E _ x)‖ = _
  rw [norm_apply_of_isAlgebraic f _ (Algebra.IsAlgebraic.isAlgebraic _),
    Place.norm_algebraMap]

variable (E : IntermediateField ℚ (AlgClosure ℚ)) [NumberField E] [ne : Normal ℚ E]

/-- At primes with Frobenius acting as a complex conjugation on the normal field,
all its elements pure of modulus one are units over that prime. -/
lemma unit_at (σ : AlgClosure ℚ →+* ℂ) (v : FinPlace ℚ) (g : AbsGal ℚ)
    (hc : ∀ x ∈ E, σ ((g * v.aFrob * g⁻¹) x) = conj (σ x))
    (x : E) (hx : HasAllNorm (x : AlgClosure ℚ) 1)
    (w : FinPlace E) (hp : w.p = v.p) : w.toPlace.abv x = 1 := by
  obtain ⟨a,ha⟩ := measure E v w hp
  let z := (g * a) (x : AlgClosure ℚ)
  have nz : ‖σ z‖ = 1 := ((hx.map (g * a)).map σ).norm
  have ze : z ∈ E := by
    unfold z
    rw [← @AlgEquiv.restrictNormal_apply _ _ _ _ _ E ne]
    exact Subtype.prop _
  have inv : z * (g * v.aFrob * g⁻¹) z = 1 := by
    apply σ.injective
    rw [map_mul, hc z ze, Complex.mul_conj, Complex.normSq_eq_norm_sq, nz]
    simp
  have t : a (x : AlgClosure ℚ) * v.aFrob (a (x : AlgClosure ℚ)) = 1 := by
    apply g.injective
    simpa [z] using inv
  have l (y) : ‖v.loc.bar (v.aFrob y)‖ = ‖v.loc.bar y‖ := by
    rw [FinPlace.aFrob, ClosureHom.bar_galMap]
    exact norm_apply_of_isAlgebraic (AbsGal.aFrob v.Comp).toAlgHom _ (Algebra.IsAlgebraic.isAlgebraic _)
  apply (sq_eq_sq₀ (w.toPlace.abv.nonneg _) zero_le_one).mp
  simpa only [map_mul, norm_mul, l, ha, map_one, norm_one, mul_one, sq] using
    congrArg (fun y => ‖v.loc.bar y‖) t

omit [Normal ℚ E] in
lemma clear (x : E) (v : FinPlace ℚ) (k : ℕ)
    (i : IsIntegral ℤ (x * v.q ^ k))
    (h : ∀ w : FinPlace E, w.p = v.p → w.toPlace.abv x = 1) :
    IsIntegral ℤ x := by
  suffices x ∈ (algebraMap (𝓞 E) E).range by
    obtain ⟨y,rfl⟩ := this
    exact y.property
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro (w : FinPlace E)
  apply (w.abv_le_one_iff x).mp
  by_cases hw : w.p = v.p
  · exact (h w hw).le
  have ge : 1 ≤ w.toPlace.abv v.q := by
    rw [FinPlace.q_rat, ← Place.norm_algebraMap, map_natCast,
      ← map_natCast (algebraMap ℚ_[w.p.val] w.Comp),
      norm_algebraMap', ← not_lt, Padic.norm_natCast_lt_one_iff]
    exact fun d => hw (Subtype.ext ((Nat.prime_dvd_prime_iff_eq w.p.prop v.p.prop).mp d))
  calc
    _ ≤ w.toPlace.abv (x * v.q ^ k) := by
      rw [map_mul, map_pow]
      exact le_mul_of_one_le_right (w.toPlace.abv.nonneg _) (one_le_pow₀ ge)
    _ ≤ _ := w.abv_int_le_one ⟨_,i⟩

omit [Normal ℚ E] in
lemma unity (x : E) (h : HasAllNorm x 1) (i : IsIntegral ℤ x) :
    x ^ Units.torsionOrder E = 1 := by
  have nz : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (h.unique hasAllNorm_zero)
  obtain ⟨n,pos,t⟩ := Embeddings.pow_eq_one_of_norm_le_one E ℂ nz i (fun φ => (h.map φ).norm.le)
  let y : 𝓞 E := ⟨x,i⟩
  have e : y ^ n = 1 := Subtype.ext t
  have u : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pos,e⟩
  let z : Units.torsion E := ⟨u.unit,isOfFinOrder_iff_pow_eq_one.mpr ⟨_,pos,Units.ext e⟩⟩
  exact congrArg (fun a : Units.torsion E => (a.val.val : E)) (@pow_card_eq_one' _ _ z)

lemma special :
    ∃ M : ℕ, 0 < M ∧ ∃ U : Set (AbsGal ℚ), IsOpen U ∧ U.Nonempty ∧
      ∀ (v : FinPlace ℚ) (g : AbsGal ℚ), g * v.aFrob * g⁻¹ ∈ U →
      ∀ x ∈ E, HasAllNorm x 1 → (∃ k : ℕ, IsIntegral ℤ (x * v.q ^ k)) → x ^ M = 1 := by
  let σ := (IsAlgClosed.lift (R := ℚ) (S := AlgClosure ℚ) (M := ℂ)).toRingHom
  obtain ⟨c,hc⟩ := conjugation σ
  refine ⟨_,Units.torsionOrder_pos E, _,
    E.fixingSubgroup_isOpen.preimage (continuous_const (y := c⁻¹) |>.mul continuous_id),
    ⟨c,?_⟩, ?_⟩
  · simp
  rintro v g hg x xe h ⟨k,hi⟩
  have cc : ∀ y ∈ E, σ ((g * v.aFrob * g⁻¹) y) = conj (σ y) := by
    intro y hy
    rw [← hc]
    simpa using congrArg (fun z => σ (c z)) ((E.mem_fixingSubgroup_iff _).mp hg y hy)
  let y : E := ⟨x,xe⟩
  refine congrArg Subtype.val (unity E y ((hasAllNorm_map_iff E.val).mp h)
    (clear E y v k ?_ (unit_at E σ v g cc y h)))
  apply (integral_image E.val.toRingHom _).mp
  rw [map_mul, map_pow, map_natCast]
  exact hi

open WithZero

lemma radical (K : Type) [Field K] [NumberField K] (w : FinPlace K)
    (hw : w.absRamIdx = 1) (x : K) (d n : ℕ)
    (hx : x ^ d = w.p.val ^ n) : d ∣ n := by
  have e := congrArg (w.valuation K) hx
  rw [map_pow, map_pow, ← map_natCast (algebraMap (𝓞 K) K),
    w.valuation_of_algebraMap, FinPlace.intValuation_p, hw] at e
  have h := congrArg log e
  rw [log_pow, log_pow, log_exp, Nat.cast_one, nsmul_eq_mul, nsmul_eq_mul, mul_neg_one] at h
  rw [← Int.natCast_dvd_natCast, ← dvd_neg, ← h]
  exact dvd_mul_right ..

/-- Both number theory inputs follow, given eventual absolute unramifiedness. -/
public theorem numberInput_of_unram (unram : ∀ (K : Type) [Field K] [NumberField K],
    ∀ᶠ w : FinPlace K in cofinite, w.absRamIdx = 1) : NumberInput := by
  intro E _ _
  let : NumberField E := ⟨⟩
  refine ⟨?_,special E⟩
  choose w eq using fun v : FinPlace ℚ => FinPlace.p_surjective (K := E) v.p
  have inj : Function.Injective w := fun v v' e => FinPlace.p_injective (by rw [← eq, ← eq, e])
  filter_upwards [inj.tendsto_cofinite.eventually (unram E)] with v hv
  intro x hx d n _ h
  apply radical E (w v) hv ⟨x,hx⟩
  apply Subtype.ext
  rw [eq, ← FinPlace.q_rat]
  simpa using h

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
