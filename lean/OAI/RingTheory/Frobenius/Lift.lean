module

public import OAI.RingTheory.Frobenius.PBasis
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# The universal property of a p-basis

For a ring with a p-basis, prescribing a homomorphism amounts to specifying its
action on the p-th powers and on the basis elements, compatibly with their p-th
power relations. This gives unique lifts across a surjection whose kernel
elements have vanishing p-th powers, once the lifts of the p-basis are chosen.
-/

public section

namespace OAI.RingTheory.Frobenius

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Reduce the exponents of an arbitrary monomial by pulling p-th powers out. -/
theorem prod_pow_eq_mul_pMonomial {ι M : Type*} [Fintype ι] [CommMonoid M]
    (p : ℕ) [NeZero p] (x : ι → M) (d : ι → ℕ) :
    ∏ i, x i ^ d i =
      (∏ i, x i ^ (d i / p)) ^ p * pMonomial x (fun i ↦ Fin.ofNat p (d i)) := by
  rw [pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul', Fin.val_ofNat, ← pow_add, Nat.div_add_mod]

variable {p : ℕ} {ι : Type*} [Finite ι] {x : ι → R}

/-- Two maps agreeing on p-th powers and on a p-spanning family are equal. -/
theorem IsPSpanning.ringHom_ext (hx : IsPSpanning p x) {f g : R →+* S}
    (hp : ∀ r, f (r ^ p) = g (r ^ p)) (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  classical
  cases nonempty_fintype ι
  ext r
  obtain ⟨c, rfl⟩ := hx r
  simp only [pSum_eq, map_sum, map_mul, hp, map_pMonomial, he]

namespace IsPBasis

section
variable [NeZero p] [IsFrobeniusExponent R p]

/-- Freeness of `R` on the `x i` subject to prescribed p-th powers,
expressed by its mapping property. -/
theorem exists_ringHom (hx : IsPBasis p x)
    (f : R →+* S) (y : ι → S) (hy : ∀ i, y i ^ p = f (x i)) :
    ∃ g : R →+* S, (∀ r, g (r ^ p) = f r) ∧ (∀ i, g (x i) = y i) := by
  classical
  cases nonempty_fintype ι
  -- substitute into the coordinate expression
  let g : R →+ S := AddMonoidHom.mk'
    (fun r ↦ ∑ e, f (hx.coeff r e) * pMonomial y e) (by
      intro a b
      simp only [hx.coeff_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
  have gMon (a : R) (e : ι → Fin p) : g (a ^ p * pMonomial x e) = f a * pMonomial y e := by
    change ∑ e', f (hx.coeff _ e') * pMonomial y e' = _
    simp only [← pSum_single, hx.coeff_pSum]
    simp [Pi.single_apply, apply_ite f]
  -- substitution works equally on arbitrary monomials
  have gAny (a : R) (d : ι → ℕ) : g (a ^ p * ∏ i, x i ^ d i) = f a * ∏ i, y i ^ d i := by
    rw [prod_pow_eq_mul_pMonomial p x d, prod_pow_eq_mul_pMonomial p y d]
    rw [← mul_assoc, ← mul_pow, gMon, map_mul, mul_assoc]
    simp only [map_prod, map_pow, ← Finset.prod_pow, pow_right_comm _ _ p, hy]
  -- hence multiplication is preserved, by distributivity
  have gMul (a b : R) : g (a * b) = g a * g b := by
    obtain ⟨c, rfl⟩ := hx.spanning a
    obtain ⟨d, rfl⟩ := hx.spanning b
    simp only [pSum_eq, Finset.sum_mul, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [gMon, gMon, mul_mul_mul_comm, mul_mul_mul_comm (f _)]
    simp only [← mul_pow, pMonomial_eq, ← Finset.prod_mul_distrib, ← pow_add]
    rw [gAny, map_mul]
  have gp (r : R) : g (r ^ p) = f r := by simpa using gAny r (fun _ ↦ 0)
  have gx (i : ι) : g (x i) = y i := by
    simpa [apply_ite ((· ^ ·) _)] using gAny 1 (fun j ↦ if j = i then 1 else 0)
  exact ⟨{ g with map_one' := by simpa using gp 1, map_mul' := gMul }, gp, gx⟩

/-- Unique map `R → S` sending `x i` to `y i` and making the triangle
given by `f` and Frobenius commute. -/
noncomputable def lift (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) : R →+* S :=
  (hx.exists_ringHom f y hy).choose

theorem lift_pow (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) (r : R) : hx.lift f y hy (r ^ p) = f r :=
  (hx.exists_ringHom f y hy).choose_spec.1 r

theorem lift_x (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) (i : ι) : hx.lift f y hy (x i) = y i :=
  (hx.exists_ringHom f y hy).choose_spec.2 i

theorem lift_pSum (hx : IsPBasis p x) (f : R →+* S) (y : ι → S)
    (hy : ∀ i, y i ^ p = f (x i)) [Fintype (ι → Fin p)] (c : (ι → Fin p) → R) :
    hx.lift f y hy (pSum p x c) = ∑ e, f (c e) * pMonomial y e := by
  simp only [pSum_eq, map_sum, map_mul, lift_pow, map_pMonomial, lift_x]

end

/-- Lifting over a kernel killed by Frobenius, with prescribed lifts of the p-basis. -/
theorem existsUnique_lift_of_isFrobeniusExponent
    [NeZero p] [IsFrobeniusExponent R p] [IsFrobeniusExponent S p]
    (hx : IsPBasis p x) (σ : S →+* T) (hsurj : Function.Surjective σ)
    (hker : ∀ a, σ a = 0 → a ^ p = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, σ (y i) = f (x i)) :
    ∃! g : R →+* S, σ.comp g = f ∧ ∀ i, g (x i) = y i := by
  -- Factor Frobenius through T.
  obtain ⟨F, hF⟩ : ∃ F : T →+* S, ∀ s, F (σ s) = s ^ p :=
    ⟨σ.liftOfSurjective hsurj ⟨frobeniusPower S p, fun a ha ↦ hker a ha⟩,
     fun s ↦ σ.liftOfSurjective_comp_apply hsurj _ _⟩
  have hy' (i : ι) : y i ^ p = (F.comp f) (x i) := by rw [← hF, hy]; rfl
  obtain ⟨g, gp, gx⟩ := hx.exists_ringHom _ y hy'
  refine ⟨g, ⟨hx.spanning.ringHom_ext ?_ ?_, gx⟩, ?_⟩
  · intro r
    rw [RingHom.comp_apply, gp, RingHom.comp_apply, map_pow]
    obtain ⟨s, hs⟩ := hsurj (f r)
    rw [← hs, hF, map_pow]
  · intro i
    rw [RingHom.comp_apply, gx, hy]
  · rintro h ⟨hh, he⟩
    refine hx.spanning.ringHom_ext ?_ (fun i ↦ (he i).trans (gx i).symm)
    intro r
    rw [gp, RingHom.comp_apply, ← hh, RingHom.comp_apply, hF, map_pow]

/-- Lifting over a kernel killed by Frobenius (version for a prime exponent). -/
theorem existsUnique_lift [Fact p.Prime] [CharP R p]
    (hx : IsPBasis p x) (σ : S →+* T) (hsurj : Function.Surjective σ)
    (hker : ∀ a, σ a = 0 → a ^ p = 0) (hchar : (p : S) = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, σ (y i) = f (x i)) :
    ∃! g : R →+* S, σ.comp g = f ∧ ∀ i, g (x i) = y i := by
  have : IsFrobeniusExponent S p := by
    cases subsingleton_or_nontrivial S
    · exact ⟨fun _ _ ↦ Subsingleton.elim ..⟩
    have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hchar
    infer_instance
  exact hx.existsUnique_lift_of_isFrobeniusExponent σ hsurj hker f y hy

end IsPBasis

end OAI.RingTheory.Frobenius
