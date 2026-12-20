module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import OAI.RingTheory.AbsoluteDerivation.Evaluation

/-!
# Localization and detection of linear terms

A family of absolute derivations detects linear terms at a prime if its
values there detect whether an element of the prime vanishes in the
cotangent space. Localizing the derivations preserves and reflects this
condition at corresponding primes.
-/

noncomputable section

namespace OAI.RingTheory.AbsoluteDerivation

@[expose] public section

/-- The specified family of derivations detects linear terms along `P`.

Intended for a prime `P`. Then this means precisely that if all these derivatives vanish
at `P` on an element of `P`, the element vanishes in the cotangent space at `P`
(by clearing a denominator). -/
def DetectsLinearTerms {R ι : Type*} [CommRing R] (D : ι → AbsoluteDerivation (.id R)) (P : Ideal R) : Prop :=
  ∀ f ∈ P, (∀ i, D i f ∈ P) → ∃ s ∉ P, s * f ∈ P ^ 2

end

/-! ## Localizing absolute derivations -/

@[expose] public section

variable {R T : Type*} [CommRing R] [CommRing T]

section Loc

variable (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- Absolute derivations along `f` out of a localization correspond to derivations
along the restriction of `f`. -/
def localizationEquiv (f : S →+* T) : AbsoluteDerivation (f.comp (algebraMap R S)) ≃ₗ[T] AbsoluteDerivation f :=
  (LinearEquiv.ofBijective _ (precomp_bijective_of_isLocalization M f)).symm

@[simp]
theorem localizationEquiv_algebraMap (f : S →+* T)
    (D : AbsoluteDerivation (f.comp (algebraMap R S))) (x : R) :
    localizationEquiv M S f D (algebraMap R S x) = D x :=
  DFunLike.congr_fun ((localizationEquiv M S f).symm_apply_apply D) x

@[simp]
theorem localizationEquiv_symm_apply (f : S →+* T) (D : AbsoluteDerivation f) (x : R) :
    (localizationEquiv M S f).symm D x = D (algebraMap R S x) :=
  rfl

include M in
theorem ext_localization {f : S →+* T} {D E : AbsoluteDerivation f}
    (h : ∀ x, D (algebraMap R S x) = E (algebraMap R S x)) : D = E :=
  (localizationEquiv M S f).symm.injective (ext h)

/-- Extend an absolute derivation to a localization. -/
def localization (D : AbsoluteDerivation (.id R)) : AbsoluteDerivation (.id S) :=
  localizationEquiv M S (.id S) (postcomp (algebraMap R S) (.id R) D)

@[simp]
theorem localization_algebraMap (D : AbsoluteDerivation (.id R)) (x : R) :
    D.localization M S (algebraMap R S x) = algebraMap R S (D x) :=
  localizationEquiv_algebraMap M S _ _ x

end Loc

/-- Specialization to a prime localization. -/
abbrev atPrime (D : AbsoluteDerivation (.id R)) (P : Ideal R) [P.IsPrime] :
    AbsoluteDerivation (.id (Localization.AtPrime P)) :=
  D.localization P.primeCompl _

@[simp]
theorem atPrime_algebraMap (D : AbsoluteDerivation (.id R)) (P : Ideal R) [P.IsPrime] (x : R) :
    D.atPrime P (algebraMap R _ x) = algebraMap R _ (D x) :=
  localization_algebraMap ..

/-- Specialization to localization away from a single element. -/
abbrev away (D : AbsoluteDerivation (.id R)) (f : R) : AbsoluteDerivation (.id (Localization.Away f)) :=
  D.localization (Submonoid.powers f) _

@[simp]
theorem away_algebraMap (D : AbsoluteDerivation (.id R)) (f x : R) :
    D.away f (algebraMap R _ x) = algebraMap R _ (D x) :=
  localization_algebraMap ..

section Fraction

variable (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- Specialization to a total fraction ring. -/
abbrev fraction (D : AbsoluteDerivation (.id R)) : AbsoluteDerivation (.id K) :=
  D.localization (nonZeroDivisors R) _

@[simp]
theorem fraction_algebraMap (D : AbsoluteDerivation (.id R)) (x : R) :
    D.fraction K (algebraMap R _ x) = algebraMap R _ (D x) :=
  localization_algebraMap ..

end Fraction

end

/-! ## Detection after localization -/

public section

open IsLocalRing

variable {R S ι : Type*} [CommRing R] [CommRing S]

section

theorem mem_pow {f : R →+* S} (D : AbsoluteDerivation f)
    {I : Ideal R} {J : Ideal S} (hf : I ≤ J.comap f)
    {n : ℕ} {x : R} (hx : x ∈ I ^ (n+1)) : D x ∈ J ^ n := by
  have hmap : I.map f ≤ J := Ideal.map_le_iff_le_comap.mpr hf
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.smul_induction_on hx (fun a ha b hb => ?_) ?_
    · rw [smul_eq_mul, D.leibniz]
      apply Ideal.add_mem
      · apply Ideal.mul_mem_right
        apply Ideal.pow_right_mono hmap (n+1)
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem f ha
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) (show f b ∈ J from hf hb)
    · intro x y hx hy
      rw [map_add]
      exact Ideal.add_mem _ hx hy

theorem mem_pow_self (D : AbsoluteDerivation (.id R)) {I : Ideal R} {n : ℕ} {x : R}
    (hx : x ∈ I ^ (n+1)) : D x ∈ I ^ n :=
  D.mem_pow (fun _ h => h) hx

theorem mem_of_mem_sq (D : AbsoluteDerivation (.id R)) {I : Ideal R} {x : R} (hx : x ∈ I ^ 2) :
    D x ∈ I := by
  simpa using D.mem_pow_self (n := 1) hx

end

section

variable {D : ι → AbsoluteDerivation (.id R)} {P : Ideal R}

theorem DetectsLinearTerms.mono {κ : Type*} {D' : κ → AbsoluteDerivation (.id R)}
    (h : DetectsLinearTerms D P) (hsub : Set.range D ⊆ Set.range D') :
    DetectsLinearTerms D' P := by
  intro x hx hx'
  apply h x hx
  intro i
  obtain ⟨j, hj⟩ := hsub ⟨i, rfl⟩
  rw [← hj]
  exact hx' j

/-- All absolute derivations collectively detect linear terms. -/
theorem DetectsLinearTerms.all_deriv (h : DetectsLinearTerms D P) : DetectsLinearTerms id P :=
  h.mono (fun d _ => ⟨d, rfl⟩)

theorem DetectsLinearTerms.mem_sq [IsLocalRing R] (h : DetectsLinearTerms D (maximalIdeal R))
    {x : R} (hx : x ∈ maximalIdeal R) (hx' : ∀ i, D i x ∈ maximalIdeal R) :
    x ∈ maximalIdeal R ^ 2 := by
  obtain ⟨s, hs, hsx⟩ := h x hx hx'
  exact (Ideal.unit_mul_mem_iff_mem _ (notMem_maximalIdeal.mp hs)).mp hsx

section Localization

variable (M : Submonoid R) [Algebra R S] [IsLocalization M S]

theorem detectsLinearTerms_localization_iff (D : ι → AbsoluteDerivation (.id R)) (Q : Ideal S) :
    DetectsLinearTerms (fun i => (D i).localization M S) Q ↔ DetectsLinearTerms D (Q.under R) := by
  constructor
  · intro h x hx hx'
    obtain ⟨s, hs, hsx⟩ := h (algebraMap R S x) hx (fun i => by
      rw [localization_algebraMap]
      exact hx' i)
    obtain ⟨⟨a, b⟩, hsb⟩ := IsLocalization.surj M s
    change s * algebraMap R S b = algebraMap R S a at hsb
    have ha : algebraMap R S a ∉ Q := by
      rwa [← hsb, Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units S b)]
    have hax : algebraMap R S (a*x) ∈ ((Q.under R)^2).map (algebraMap R S) := by
      rw [Ideal.map_pow, IsLocalization.map_under M, map_mul, ← hsb, mul_right_comm]
      exact Ideal.mul_mem_right _ _ hsx
    obtain ⟨t, ht, ht'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M ..).mp hax
    refine ⟨t*a, ?_, by rwa [mul_assoc]⟩
    change algebraMap R S (t*a) ∉ Q
    rwa [map_mul, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S (⟨t, ht⟩ : M))]
  · intro h y hy hy'
    obtain ⟨⟨a, b⟩, hyb⟩ := IsLocalization.surj M y
    change y * algebraMap R S b = algebraMap R S a at hyb
    have ha : a ∈ Q.under R := by
      change algebraMap R S a ∈ Q
      rw [← hyb]
      exact Ideal.mul_mem_right _ _ hy
    have ha' (i) : D i a ∈ Q.under R := by
      change algebraMap R S (D i a) ∈ Q
      rw [← localization_algebraMap M, ← hyb, leibniz]
      exact Q.add_mem (Q.mul_mem_right _ hy) (Q.mul_mem_right _ (hy' i))
    obtain ⟨s, hs, hsa⟩ := h a ha ha'
    refine ⟨algebraMap R S s, hs, ?_⟩
    have := Ideal.mem_map_of_mem (algebraMap R S) hsa
    rwa [Ideal.map_pow, IsLocalization.map_under M, map_mul, ← hyb, ← mul_assoc,
      Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units S b)] at this

theorem DetectsLinearTerms.localization (Q : Ideal S) (h : DetectsLinearTerms D (Q.under R)) :
    DetectsLinearTerms (fun i => (D i).localization M S) Q :=
  (detectsLinearTerms_localization_iff ..).mpr h

end Localization

theorem detectsLinearTerms_atPrime_iff (D : ι → AbsoluteDerivation (.id R)) (P : Ideal R) [P.IsPrime] :
    DetectsLinearTerms (fun i => (D i).atPrime P) (maximalIdeal _) ↔ DetectsLinearTerms D P := by
  rw [detectsLinearTerms_localization_iff, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P]

theorem DetectsLinearTerms.atPrime [P.IsPrime] (h : DetectsLinearTerms D P) :
    DetectsLinearTerms (fun i => (D i).atPrime P) (maximalIdeal _) :=
  (detectsLinearTerms_atPrime_iff ..).mpr h

end

end

end OAI.RingTheory.AbsoluteDerivation
