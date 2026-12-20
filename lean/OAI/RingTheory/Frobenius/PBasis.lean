module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Absolute p-bases and Cartier coefficients

For a finite family `x` in a commutative ring, `pSum p x` sends a family
of coefficients to the sum of their p-th powers times the corresponding
monomials in `x` with exponents below `p`. Injectivity gives p-independence
and surjectivity gives p-spanning. For a p-basis the inverse map
`IsPBasis.coeff` recovers the Cartier coefficients.

For nonzero exponents with additive power map, the expansion is additive.
This includes iterated Frobenius in prime characteristic.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius

noncomputable section

variable {p : ℕ} {ι : Type*}

section Monomial

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

/-- A monomial with exponents in `[0,p)`. -/
def pMonomial [Finite ι] (x : ι → M) (e : ι → Fin p) : M :=
  letI := Fintype.ofFinite ι
  ∏ i, x i ^ (e i).val

theorem pMonomial_eq [inst : Fintype ι] (x : ι → M) (e : ι → Fin p) :
    pMonomial x e = ∏ i, x i ^ (e i).val := by
  unfold pMonomial
  rw [Subsingleton.elim (Fintype.ofFinite ι) inst]

variable [Finite ι]

@[simp] theorem pMonomial_zero [NeZero p] (x : ι → M) :
    pMonomial x (0 : ι → Fin p) = 1 := by
  let := Fintype.ofFinite ι
  simp [pMonomial_eq]

theorem pMonomial_single [NeZero p] [DecidableEq ι] (x : ι → M) (i : ι) (a : Fin p) :
    pMonomial x (Pi.single i a) = x i ^ a.val := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Fin.val_zero, pow_zero]
  · simp

@[simp] theorem pMonomial_single_one [Fact (1 < p)] [DecidableEq ι] (x : ι → M) (i : ι) :
    pMonomial x (Pi.single i (1 : Fin p)) = x i := by
  rw [pMonomial_single, Fin.val_one', Nat.mod_eq_of_lt Fact.out, pow_one]

theorem map_pMonomial {F : Type*} [FunLike F M N] [MonoidHomClass F M N]
    (f : F) (x : ι → M) (e : ι → Fin p) :
    f (pMonomial x e) = pMonomial (fun i => f (x i)) e := by
  let := Fintype.ofFinite ι
  simp only [pMonomial_eq, map_prod, map_pow]

@[simp] theorem pMonomial_one (e : ι → Fin p) :
    pMonomial (1 : ι → M) e = 1 := by
  let := Fintype.ofFinite ι
  simp [pMonomial_eq]

theorem pMonomial_mul (x y : ι → M) (e : ι → Fin p) :
    pMonomial (x * y) e = pMonomial x e * pMonomial y e := by
  let := Fintype.ofFinite ι
  simp only [pMonomial_eq, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem pMonomial_pow (x : ι → M) (k : ℕ) (e : ι → Fin p) :
    pMonomial (x ^ k) e = pMonomial x e ^ k :=
  (map_pMonomial (powMonoidHom k) x e).symm

end Monomial

/-! ## Basic definitions -/

variable {R S : Type*} [CommRing R] [CommRing S]
variable [Finite ι]

/-- Sum of p-monomials in `x` with p-th power coefficients. -/
def pSum (p : ℕ) (x : ι → R) (c : (ι → Fin p) → R) : R :=
  letI := Fintype.ofFinite (ι → Fin p)
  ∑ e, c e ^ p * pMonomial x e

theorem pSum_eq (p : ℕ) [inst : Fintype (ι → Fin p)]
    (x : ι → R) (c : (ι → Fin p) → R) :
    pSum p x c = ∑ e, c e ^ p * pMonomial x e := by
  unfold pSum
  rw [Subsingleton.elim (Fintype.ofFinite (ι → Fin p)) inst]

/-- The monomials with exponents less than `p` are independent with respect to `p`-th powers.
We use the strong formulation: injectivity of the map from a free `R`-module to the Frobenius
pushforward. (Thus for `p` the positive characteristic, this implies `R` reduced.) -/
def IsPIndependent (p : ℕ) (x : ι → R) : Prop :=
  Function.Injective (pSum p x)

/-- Every element has a `pSum`-expansion. -/
def IsPSpanning (p : ℕ) (x : ι → R) : Prop :=
  Function.Surjective (pSum p x)

/-- An absolute p-basis. We use the strong formulation: the restriction of scalars of `R`
along Frobenius is free over `R` with basis given by the monomials in `x` with exponents
less than `p`. For a reduced ring of characteristic p this is equivalent to these monomials
giving a basis over the subring of p-th powers.

Although normally used with `p` a prime and the characteristic of the ring, we don't require
this in the definition. In particular we can also use a power of the characteristic. -/
def IsPBasis (p : ℕ) (x : ι → R) : Prop :=
  Function.Bijective (pSum p x)

theorem isPBasis_iff (p : ℕ) (x : ι → R) :
    IsPBasis p x ↔ IsPIndependent p x ∧ IsPSpanning p x :=
  Iff.rfl

variable {x : ι → R}

theorem IsPBasis.independent (h : IsPBasis p x) : IsPIndependent p x :=
  h.1

theorem IsPBasis.spanning (h : IsPBasis p x) : IsPSpanning p x :=
  h.2

theorem IsPBasis.injective_pSum (h : IsPBasis p x) : Function.Injective (pSum p x) :=
  h.1

theorem IsPBasis.surjective_pSum (h : IsPBasis p x) : Function.Surjective (pSum p x) :=
  h.2

theorem IsPIndependent.injective_pSum (h : IsPIndependent p x) :
    Function.Injective (pSum p x) := h

theorem IsPSpanning.surjective_pSum (h : IsPSpanning p x) :
    Function.Surjective (pSum p x) := h

/-- Cartier components with respect to a p-basis. -/
def IsPBasis.coeff (h : IsPBasis p x) (r : R) : (ι → Fin p) → R :=
  (Equiv.ofBijective (pSum p x) h).symm r

@[simp] theorem IsPBasis.coeff_pSum (h : IsPBasis p x) (c : (ι → Fin p) → R) :
    h.coeff (pSum p x c) = c :=
  (Equiv.ofBijective _ h).symm_apply_apply _

@[simp] theorem IsPBasis.pSum_coeff (h : IsPBasis p x) (r : R) :
    pSum p x (h.coeff r) = r :=
  (Equiv.ofBijective _ h).apply_symm_apply _

theorem IsPBasis.coeff_injective (h : IsPBasis p x) :
    Function.Injective h.coeff :=
  (Equiv.ofBijective _ h).symm.injective

theorem IsPBasis.coeff_eq_iff (h : IsPBasis p x) (r : R) (c : (ι → Fin p) → R) :
    h.coeff r = c ↔ r = pSum p x c :=
  (Equiv.ofBijective _ h).symm_apply_eq

theorem map_pSum {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (p : ℕ) (x : ι → R) (c : (ι → Fin p) → R) :
    f (pSum p x c) = pSum p (fun i => f (x i)) (fun e => f (c e)) := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, map_sum, map_mul, map_pow, map_pMonomial]

theorem IsPBasis.map_coeff {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (h : IsPBasis p x) (f : F) (hx : IsPBasis p (fun i => f (x i)))
    (r : R) (e : ι → Fin p) :
    f (h.coeff r e) = hx.coeff (f r) e := by
  exact congrFun
    ((hx.coeff_eq_iff _ (fun e => f (h.coeff r e))).2
      (by rw [← map_pSum, h.pSum_coeff])).symm _

theorem pSum_smul (p : ℕ) (x : ι → R) (r : R) (c : (ι → Fin p) → R) :
    pSum p x (r • c) = r ^ p * pSum p x c := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc, Finset.mul_sum]

theorem IsPBasis.coeff_pow_mul (h : IsPBasis p x) (a r : R) :
    h.coeff (a ^ p * r) = a • h.coeff r :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_smul, h.pSum_coeff])

theorem IsPIndependent.of_map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPIndependent p (fun i => f (x i))) (hf : Function.Injective f) :
    IsPIndependent p x := by
  intro a b hab
  have h' := congrArg f hab
  rw [map_pSum, map_pSum] at h'
  exact funext fun e => hf (congrFun (h h') e)

theorem IsPSpanning.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPSpanning p x) (hf : Function.Surjective f) :
    IsPSpanning p (fun i => f (x i)) := by
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, (map_pSum f _ x c).symm⟩

theorem IsPIndependent.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPIndependent p x) (hf : Function.Bijective f) :
    IsPIndependent p (fun i => f (x i)) := by
  intro a b hab
  choose a' ha using fun e => hf.2 (a e)
  choose b' hb using fun e => hf.2 (b e)
  rw [← funext ha, ← funext hb] at hab ⊢
  rw [← map_pSum, ← map_pSum] at hab
  rw [h (hf.1 hab)]

theorem IsPBasis.map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (h : IsPBasis p x) (hf : Function.Bijective f) :
    IsPBasis p (fun i => f (x i)) :=
  ⟨h.independent.map f hf, h.spanning.map f hf.2⟩

section Single

@[simp] theorem pSum_zero (p : ℕ) [NeZero p] (x : ι → R) :
    pSum p x 0 = 0 := by
  let := Fintype.ofFinite (ι → Fin p)
  simp [pSum_eq, NeZero.ne]

theorem pSum_single (p : ℕ) [NeZero p] [DecidableEq (ι → Fin p)] (x : ι → R)
    (e : ι → Fin p) (r : R) :
    pSum p x (Pi.single e r) = r ^ p * pMonomial x e := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, Finset.sum_eq_single e, Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_pow (NeZero.ne p), zero_mul]
  · simp

@[simp] theorem IsPBasis.coeff_zero [NeZero p] (h : IsPBasis p x) :
    h.coeff 0 = 0 :=
  (h.coeff_eq_iff _ _).2 (pSum_zero p x).symm

section
variable [NeZero p] [DecidableEq (ι → Fin p)]

theorem IsPBasis.coeff_pMonomial (h : IsPBasis p x) (e : ι → Fin p) :
    h.coeff (pMonomial x e) = Pi.single e 1 :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_single, one_pow, one_mul])

theorem IsPBasis.coeff_one (h : IsPBasis p x) :
    h.coeff 1 = Pi.single 0 1 := by
  simpa only [pMonomial_zero] using h.coeff_pMonomial 0

theorem IsPBasis.coeff_pow (h : IsPBasis p x) (r : R) :
    h.coeff (r ^ p) = Pi.single 0 r :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_single, pMonomial_zero, mul_one])

end

theorem IsPBasis.coeff_self [Fact (1 < p)] [DecidableEq ι] [DecidableEq (ι → Fin p)]
    (h : IsPBasis p x) (i : ι) :
    h.coeff (x i) = Pi.single (Pi.single i 1) 1 := by
  rw [← h.coeff_pMonomial, pMonomial_single_one]

theorem IsPIndependent.pow_injective [NeZero p] (h : IsPIndependent p x) :
    Function.Injective (fun r : R => r ^ p) := by
  classical
  intro a b hab
  change a ^ p = b ^ p at hab
  have : (Pi.single 0 a : (ι → Fin p) → R) = Pi.single 0 b :=
    h (by rw [pSum_single, pSum_single, hab])
  simpa only [Pi.single_eq_same] using congrFun this 0

end Single

theorem IsPIndependent.isReduced [Fact (1 < p)] (h : IsPIndependent p x) :
    IsReduced R := by
  have hp : 2 ≤ p := (Fact.out : 1 < p)
  refine ⟨?_⟩
  rintro r ⟨n, hn⟩
  induction n with
  | zero =>
    have : r ^ 1 = 0 := pow_eq_zero_of_le (by decide : 0 ≤ 1) hn
    rwa [pow_one] at this
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at hn
    | succ n =>
      apply ih
      apply h.pow_injective
      change (r ^ (n + 1)) ^ p = 0 ^ p
      rw [zero_pow (NeZero.ne _), ← pow_mul]
      exact pow_eq_zero_of_le
        (le_trans (by omega) (Nat.mul_le_mul_left (n + 1) hp)) hn

theorem IsPBasis.isReduced [Fact (1 < p)] (h : IsPBasis p x) :
    IsReduced R :=
  h.independent.isReduced

/-! ## Additivity for Frobenius powers -/

/-- Raising to this exponent preserves addition. In prime characteristic this
includes every power of the characteristic. -/
class IsFrobeniusExponent (R : Type*) [CommRing R] (p : ℕ) : Prop where
  add_pow : ∀ a b : R, (a + b) ^ p = a ^ p + b ^ p

instance (priority := 100) [ExpChar R p] : IsFrobeniusExponent R p :=
  ⟨fun a b => add_pow_expChar a b p⟩

instance [ExpChar R p] (n : ℕ) : IsFrobeniusExponent R (p ^ n) :=
  ⟨fun a b => add_pow_expChar_pow a b p n⟩

instance : IsFrobeniusExponent R 1 :=
  ⟨fun a b => by simp⟩

/-- Ring endomorphism for an `IsFrobeniusExponent` exponent. -/
def frobeniusPower (R : Type*) [CommRing R] (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] :
    R →+* R where
  toFun a := a ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow ..
  map_zero' := zero_pow (NeZero.ne _)
  map_add' := IsFrobeniusExponent.add_pow

theorem frobeniusPower_apply (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (a : R) :
    frobeniusPower R p a = a ^ p := rfl

theorem pSum_add (p : ℕ) [IsFrobeniusExponent R p] (x : ι → R) (a b : (ι → Fin p) → R) :
    pSum p x (a + b) = pSum p x a + pSum p x b := by
  let := Fintype.ofFinite (ι → Fin p)
  simp only [pSum_eq, Pi.add_apply, IsFrobeniusExponent.add_pow, add_mul, Finset.sum_add_distrib]

/-- Additive form of `pSum`. -/
def pSumHom (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (x : ι → R) :
    ((ι → Fin p) → R) →+ R where
  toFun := pSum p x
  map_zero' := pSum_zero _ _
  map_add' := pSum_add _ _

section
variable (p : ℕ) [IsFrobeniusExponent R p] [NeZero p] (x : ι → R)

theorem pSumHom_apply (a : (ι → Fin p) → R) : pSumHom p x a = pSum p x a := rfl

theorem pSum_neg (a : (ι → Fin p) → R) : pSum p x (-a) = -pSum p x a :=
  map_neg (pSumHom p x) _

theorem pSum_sub (a b : (ι → Fin p) → R) :
    pSum p x (a - b) = pSum p x a - pSum p x b :=
  map_sub (pSumHom p x) _ _

theorem pSum_sum {J : Type*} (s : Finset J) (a : J → (ι → Fin p) → R) :
    pSum p x (∑ j ∈ s, a j) = ∑ j ∈ s, pSum p x (a j) :=
  map_sum (pSumHom p x) _ _

theorem isPIndependent_iff :
    IsPIndependent p x ↔ ∀ c, pSum p x c = 0 → c = 0 := by
  constructor
  · intro h c hc
    exact h (hc.trans (pSum_zero _ _).symm)
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [pSum_sub, hab, sub_self]))

end

variable [IsFrobeniusExponent R p]

theorem IsPBasis.coeff_add (h : IsPBasis p x) (a b : R) :
    h.coeff (a + b) = h.coeff a + h.coeff b :=
  (h.coeff_eq_iff _ _).2 (by rw [pSum_add, h.pSum_coeff, h.pSum_coeff])

/-- Cartier decomposition as an additive isomorphism. -/
def IsPBasis.coeffEquiv (h : IsPBasis p x) : R ≃+ ((ι → Fin p) → R) where
  toFun := h.coeff
  invFun := pSum p x
  left_inv := h.pSum_coeff
  right_inv := h.coeff_pSum
  map_add' := h.coeff_add

theorem IsPBasis.coeff_neg (h : IsPBasis p x) (a : R) :
    h.coeff (-a) = -h.coeff a :=
  map_neg h.coeffEquiv _

theorem IsPBasis.coeff_sub (h : IsPBasis p x) (a b : R) :
    h.coeff (a - b) = h.coeff a - h.coeff b :=
  map_sub h.coeffEquiv _ _

theorem IsPBasis.coeff_sum (h : IsPBasis p x) {J : Type*} (s : Finset J) (a : J → R) :
    h.coeff (∑ j ∈ s, a j) = ∑ j ∈ s, h.coeff (a j) :=
  map_sum h.coeffEquiv _ _

end

end OAI.RingTheory.Frobenius
