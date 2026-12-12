module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Puiseux theorem in characteristic zero

We expand a DVR with section of its residue field into power series, correct
the parameter so a given element expands to a pure power, and apply this at
a prime above the parameter in a finite extension of the Laurent series field.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
open PowerSeries Function
open scoped LaurentSeries

private lemma mulAux {S : Type*} [CommRing S] (a x b y s : S) :
    (a+s*x)*(b+s*y) = a*b + s*(a*y + x*(b+s*y)) := by ring

/-- Expansion at a regular parameter, with chosen residue section. -/
theorem exists_expansion {k R : Type*} [CommRing k] [CommRing R] (i : k →+* R)
    (r : R →+* k) (hri : ∀ a, r (i a) = a)
    {t : R} (ht : IsLeftRegular t) (hr : ∀ x, r x = 0 ↔ t ∣ x) :
    ∃ f : R →+* k⟦X⟧, (∀ a, f (i a) = C a) ∧ (∀ x, constantCoeff (f x) = r x) ∧ f t = X := by
  have h (x : R) : ∃ y, x = i (r x) + t * y := by
    obtain ⟨y, hy⟩ := (hr (x - i (r x))).mp (by rw [map_sub, hri, sub_self])
    exact ⟨y, by rw [← hy, add_sub_cancel]⟩
  have decomp (x : R) : ∃ a y, x = i a + t * y := ⟨r x, h x⟩
  choose D hD using h
  let f (x : R) := mk fun n => r (D^[n] x)
  have cc (x : R) : constantCoeff (f x) = r x :=
    by rw [← coeff_zero_eq_constantCoeff, coeff_mk, iterate_zero_apply]
  have step (a : k) (x : R) : f (i a + t * x) = C a + X * f x := by
    have rt : r (i a + t * x) = a :=
      by rw [map_add, hri, (hr _).mpr (dvd_mul_right t x), add_zero]
    have d : x = D (i a + t * x) := by
      have := hD (i a + t * x)
      rw [rt] at this
      exact ht (add_left_cancel this)
    ext (_ | n)
    · simp [coeff_zero_eq_constantCoeff, cc, rt]
    · rw [coeff_mk, iterate_succ_apply, ← d, map_add, coeff_succ_X_mul, coeff_mk, coeff_C,
          ite_eq_right (Nat.succ_ne_zero n), zero_add]
  have add (x y : R) : f (x+y) = f x + f y := by
    ext n; rw [map_add]
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, cc, cc, cc, map_add]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [add_add_add_comm, ← map_add, ← mul_add, step, step, step]
      simpa only [map_add, coeff_succ_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_add]
        using ih x y
  have zero : f 0 = 0 := by simpa using add 0 0
  have const (a : k) : f (i a) = C a := by simpa [zero] using step a 0
  have one : f 1 = 1 := by simpa using const 1
  have mul (x y : R) : f (x*y) = f x * f y := by
    ext n
    induction n generalizing x y with
    | zero => rw [coeff_zero_eq_constantCoeff, map_mul, cc, cc, cc, map_mul]
    | succ n ih =>
      obtain ⟨a, x, rfl⟩ := decomp x
      obtain ⟨b, y, rfl⟩ := decomp y
      rw [step, step, mulAux, mulAux (C a), ← map_mul, step, map_mul]
      rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, add, map_add, map_add,
          ih, ih, const, step]
  refine ⟨{ toFun := f, map_zero' := zero, map_one' := one, map_add' := add,
            map_mul' := mul }, const, cc, ?_⟩
  change f t = X
  simpa [one] using step 0 1

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem exists_root_unit {u : K⟦X⟧} (hu : IsUnit u) {n : ℕ} (hn : 0 < n) :
    ∃ v, IsUnit v ∧ v ^ n = u := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hn
  have ha' : a ≠ 0 := by
    rintro rfl
    exact (hu.map constantCoeff).ne_zero (ha.symm.trans (zero_pow hn.ne'))
  obtain ⟨v, hv, h'⟩ := HenselianRing.is_henselian (I := Ideal.span {X})
    _ (Polynomial.monic_X_pow_sub_C u hn.ne') (C a)
    (by simp [Ideal.mem_span_singleton, X_dvd_iff, ha])
    (by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, map_sub, Polynomial.derivative_X_pow]
      simp [ha', hn.ne'])
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, sub_eq_zero, constantCoeff_C] at h'
  exact ⟨v, by rw [isUnit_iff_constantCoeff, h']; exact ha'.isUnit,
    by simpa [Polynomial.IsRoot, sub_eq_zero] using hv⟩

open IsDiscreteValuationRing IsLocalRing in
/-- A DVR with residue section, into power series, prescribing a
pure-power expansion for a nonzero element of the maximal ideal. -/
theorem exists_expansion_dvr {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    (i : K →+* D) (r : D →+* K) (hri : ∀ a, r (i a) = a)
    {x : D} (hx0 : x ≠ 0) (hx : r x = 0) :
    ∃ (e : ℕ+) (g : D →+* K⟦X⟧), Injective g ∧ (∀ a, g (i a) = C a) ∧ g x = X ^ (e : ℕ) := by
  have hk := ker_eq_maximalIdeal r (fun a => ⟨_, hri a⟩)
  obtain ⟨t, ht⟩ := exists_irreducible D
  obtain ⟨f, hf, -, hft⟩ := exists_expansion i r hri (t := t)
    (mul_right_injective₀ ht.ne_zero)
    (fun _ => by rw [← RingHom.mem_ker, hk, ht.maximalIdeal_eq, Ideal.mem_span_singleton])
  obtain ⟨e, u, he⟩ := eq_unit_mul_pow_irreducible hx0 ht
  have he0 : 0 < e := Nat.pos_of_ne_zero (by
    rintro rfl; rw [he, pow_zero, mul_one] at hx
    exact (u.isUnit.map r).ne_zero hx)
  obtain ⟨v, hv, hve⟩ := exists_root_unit (u.isUnit.map f) he0
  -- second parameter change: the expansion in v * X
  obtain ⟨g, hg, -, hgX⟩ := exists_expansion C constantCoeff constantCoeff_C (t := v * X)
    (mul_right_injective₀ (mul_ne_zero hv.ne_zero X_ne_zero))
    (fun _ => by rw [← Ideal.mem_span_singleton, Ideal.span_singleton_mul_left_unit hv,
      Ideal.mem_span_singleton, X_dvd_iff])
  have h : g.comp f x = X ^ e := by
    rw [he, RingHom.comp_apply, map_mul f, map_pow, hft, ← hve, ← mul_pow, map_pow, hgX]
  refine ⟨⟨e, he0⟩, g.comp f, ?_, fun a => by rw [RingHom.comp_apply, hf, hg], h⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have hkm := eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)
  rw [← RingHom.mem_ker, hk, ← hkm, RingHom.mem_ker, h] at hx
  exact pow_ne_zero e X_ne_zero hx

omit [CharZero K] in
/-- Extend a point to an integral extension. -/
theorem extends_point {R : Type*} [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (h : Injective (algebraMap R B)) (f : R →+* K) :
    ∃ g : B →+* K, ∀ x, g (algebraMap R B x) = f x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQP⟩ := P.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) (by
    change RingHom.ker _ ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (R ⧸ P) K := f.kerLift.toAlgebra
  have : Module.IsTorsionFree (R ⧸ P) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr f.kerLift_injective
  let g : (B ⧸ Q) →ₐ[R ⧸ P] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun x => g.commutes (Ideal.Quotient.mk P x)⟩

theorem series_ext {R S : Type*} [CommRing R] [CommRing S] (f g : R⟦X⟧ →+* S⟦X⟧)
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) (hg : X ∣ g X)
    (x : R⟦X⟧) : f x = g x := by
  have h (n : ℕ) : X ^ n ∣ f x - g x := by
    induction n generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      let a := constantCoeff x
      obtain ⟨y, hy⟩ : X ∣ x - C a := X_dvd_iff.mpr (by simp [a])
      rw [pow_succ', sub_eq_iff_eq_add.mp hy, map_add, map_add, hC, add_sub_add_right_eq_sub,
          map_mul, map_mul, hX, ← mul_sub]
      exact mul_dvd_mul hg (ih y)
  ext n
  have := X_pow_dvd_iff.mp (h (n+1)) n (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

/-- Expand a Dedekind extension at a prime over X. -/
theorem exists_expansion_integral (B : Type*) [CommRing B] [IsDedekindDomain B]
    [Algebra K⟦X⟧ B] [Algebra.IsIntegral K⟦X⟧ B] (hi : Injective (algebraMap K⟦X⟧ B)) :
    ∃ (e : ℕ+) (f : B →+* K⟦X⟧), Injective f ∧
      ∀ x, f (algebraMap K⟦X⟧ B x) = expand e e.pos.ne' x := by
  let i := algebraMap K⟦X⟧ B
  obtain ⟨r, hr⟩ := extends_point B hi constantCoeff
  let P := RingHom.ker r
  have : P.IsPrime := RingHom.ker_isPrime _
  have hx0 : i X ≠ 0 := (map_ne_zero_iff i hi).mpr X_ne_zero
  have hx : r (i X) = 0 := (hr X).trans constantCoeff_X
  have hp : P ≠ ⊥ := by
    intro h
    have : i X ∈ P := hx
    rw [h] at this; exact hx0 this
  let D := Localization.AtPrime P
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hp D
  let j := algebraMap B D
  have hj : Injective j := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  let s : D →+* K := IsLocalization.lift (g := r)
    (fun y : P.primeCompl => isUnit_iff_ne_zero.mpr y.2)
  have hs (y) : s (j y) = r y := IsLocalization.lift_eq _ _
  obtain ⟨e, g, hg, hC, hX⟩ := exists_expansion_dvr (j.comp (i.comp C)) s
    (fun a => (hs _).trans ((hr _).trans (constantCoeff_C a)))
    ((map_ne_zero_iff j hj).mpr hx0) ((hs _).trans hx)
  refine ⟨e, g.comp j, hg.comp hj, series_ext ((g.comp j).comp i)
    (expand e e.pos.ne').toRingHom (fun a => (hC a).trans (expand_C ..).symm)
    (hX.trans (expand_X ..).symm) ?_⟩
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X]
  exact dvd_pow_self _ e.pos.ne'

/-- A finite extension of the Laurent series field embeds after a root extraction. -/
theorem exists_expand_lift (K L : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L] :
    ∃ (e : ℕ+) (φ : L →+* K⸨X⸩), φ.comp (algebraMap K⸨X⸩ L) =
      (LaurentSeries.expand e).toRingHom := by
  let i := algebraMap K⟦X⟧ K⸨X⸩
  let j := algebraMap K⸨X⸩ L
  let : Algebra K⟦X⟧ L := (j.comp i).toAlgebra
  have : IsScalarTower K⟦X⟧ K⸨X⸩ L := .of_algebraMap_eq fun _ => rfl
  have hi : Injective i := IsFractionRing.injective ..
  let B := integralClosure K⟦X⟧ L
  have := IsIntegralClosure.isDedekindDomain K⟦X⟧ K⸨X⸩ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension K⟦X⟧ K⸨X⸩ L B
  have hb : Injective (algebraMap K⟦X⟧ B) :=
    fun _ _ h => hi (j.injective (congrArg (algebraMap B L) h))
  obtain ⟨e, g, hg, h⟩ := exists_expansion_integral B hb
  have hg' : Injective (i.comp g) := hi.comp hg
  refine ⟨e, IsFractionRing.lift hg', IsLocalization.ringHom_ext
    (nonZeroDivisors K⟦X⟧) (RingHom.ext fun x => ?_)⟩
  change (IsFractionRing.lift hg') (algebraMap B L (algebraMap K⟦X⟧ B x)) = _
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, h]
  exact (LaurentSeries.expand_coe e x).symm

/-- Newton–Puiseux splitting. -/
theorem splits (P : Polynomial K⸨X⸩) :
    ∃ e : ℕ+, (P.map (LaurentSeries.expand e).toRingHom).Splits := by
  obtain ⟨e, φ, h⟩ := exists_expand_lift K P.SplittingField
  exact ⟨e, by rw [← h, ← Polynomial.map_map]; exact (Polynomial.SplittingField.splits P).map φ⟩

open Polynomial
open scoped TensorProduct

private theorem equiv_pi {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyUnramified k B]
    {s : Set B} (hs : Algebra.adjoin k s = ⊤) {P : Polynomial k}
    (hp : P ≠ 0) (hsplit : P.Splits) (h : ∀ x ∈ s, aeval x P = 0) :
    ∃ n : ℕ, Nonempty (B ≃ₐ[k] (Fin n → k)) := by
  have := Algebra.FormallyUnramified.isReduced_of_field k B
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have surj (i : MaximalSpectrum B) : Surjective (algebraMap k (B ⧸ i.asIdeal)) := by
    let q := Ideal.Quotient.mkₐ k i.asIdeal
    have hc : Algebra.adjoin k s ≤ (⊥ : Subalgebra k (B ⧸ i.asIdeal)).comap q := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      change q x ∈ (algebraMap k _).range
      apply hsplit.mem_range_of_isRoot hp
      rw [IsRoot, eval_map_algebraMap, aeval_algHom_apply, h x hx, map_zero]
    rw [hs] at hc
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hc (Algebra.mem_top (x := x))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (MaximalSpectrum B)
  let g (i : MaximalSpectrum B) :=
    (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ i.asIdeal))
      ⟨(algebraMap k _).injective, surj i⟩).symm
  exact ⟨n, ⟨((IsArtinianRing.equivPi B).restrictScalars k).trans <|
    (AlgEquiv.piCongrRight g).trans (AlgEquiv.piCongrLeft' k (fun _ => k) e)⟩⟩

/-- Pull back a finite unramified algebra to a Laurent series field, then
split it as a product after a root extraction. -/
theorem splits_tensor {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.FormallyUnramified R A] (f : R →+* K⸨X⸩) :
    ∃ e : ℕ+,
      letI := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
      ∃ n : ℕ, Nonempty ((K⸨X⸩ ⊗[R] A) ≃ₐ[K⸨X⸩] (Fin n → K⸨X⸩)) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have : Nontrivial R := f.domain_nontrivial
  choose p hp hr using fun x : A => Algebra.IsIntegral.isIntegral (R := R) x
  let P := ∏ x ∈ s, p x
  have hm : P.Monic := monic_prod_of_monic _ _ (fun x _ => hp x)
  obtain ⟨e, he⟩ := splits (P.map f)
  refine ⟨e, ?_⟩
  let := ((LaurentSeries.expand e).toRingHom.comp f).toAlgebra
  rw [map_map] at he
  change (P.map (algebraMap R K⸨X⸩)).Splits at he
  refine equiv_pi (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs)
    (hm.map _).ne_zero he ?_
  rintro _ ⟨x, hx, rfl⟩
  change aeval (Algebra.TensorProduct.includeRight (A := K⸨X⸩) (R := R) x) _ = 0
  rw [aeval_map_algebraMap, aeval_algHom_apply]
  have h : aeval x P = 0 := by
    unfold P; rw [map_prod]
    exact Finset.prod_eq_zero hx (hr x)
  rw [h, map_zero]

end OAI.NumberTheory.Transcendence.MumfordTate.Puiseux
