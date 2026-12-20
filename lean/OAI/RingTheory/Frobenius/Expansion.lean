module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import OAI.RingTheory.Frobenius.PBasis

/-!
# Absolute p-bases of arbitrary cardinality

Both the monomials in a p-expansion and their coefficients have finite support.
The exponents are strictly less than `p`. Injectivity of `PBasis.pExpansion` gives
`PIndependent`, surjectivity gives `PSpans`, and bijectivity gives `PBasis`.
Its inverse `PBasis.coeff` extracts Cartier coefficients.

The index type can be infinite. The equivalence with the finite definitions
`IsPIndependent`, `IsPSpanning` and `IsPBasis` is in `Frobenius.ExpansionSpan`.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.Frobenius

section

open Function

variable {ι R : Type*}

/-- Index of a p-monomial. -/
@[ext (iff := false)]
structure PIndex (p : ℕ) (ι : Type*) where
  val : ι →₀ ℕ
  isLt : ∀ i, val i < p

namespace PIndex

variable {p : ℕ}

lemma val_injective : Injective (val : PIndex p ι → _) :=
  fun _ _ h => PIndex.ext h

instance : CoeOut (PIndex p ι) (ι →₀ ℕ) := ⟨val⟩

instance : CoeFun (PIndex p ι) (fun _ => ι → ℕ) := ⟨fun e => e.val⟩

variable [NeZero p]

instance : Zero (PIndex p ι) := ⟨⟨0, fun _ => NeZero.pos p⟩⟩

@[simp] lemma val_zero : (0 : PIndex p ι).val = 0 := rfl

end PIndex

/-- Monomial in `x`, with exponents `e`. -/
def PBasis.powMonomial [CommMonoid R] (x : ι → R) (e : ι →₀ ℕ) : R :=
  e.prod fun i n => x i ^ n

variable [CommRing R]

open PBasis

/-- Sum of p-monomials in `x` with p-th power coefficients. -/
def PBasis.pExpansion (p : ℕ) (x : ι → R) (c : PIndex p ι →₀ R) : R :=
  c.sum fun e a => a ^ p * PBasis.powMonomial x e

/-- Injectivity of p-expansion in `x`: in characteristic p, linear independence
of the p-monomials as elements of the Frobenius pushforward. -/
def PIndependent (p : ℕ) (x : ι → R) : Prop :=
  Injective (PBasis.pExpansion p x)

/-- Every element has a p-expansion in `x`. -/
def PSpans (p : ℕ) (x : ι → R) : Prop :=
  Surjective (PBasis.pExpansion p x)

/-- An absolute p-basis: bijectivity of p-expansion. -/
def PBasis (p : ℕ) (x : ι → R) : Prop :=
  Bijective (PBasis.pExpansion p x)

variable {p : ℕ} {x : ι → R}

lemma pBasis_iff : PBasis p x ↔ PIndependent p x ∧ PSpans p x :=
  Iff.rfl

lemma PBasis.independent (h : PBasis p x) : PIndependent p x := h.1

lemma PBasis.spans (h : PBasis p x) : PSpans p x := h.2

lemma PIndependent.injective_pExpansion (h : PIndependent p x) :
    Injective (PBasis.pExpansion p x) := h

lemma PSpans.surjective_pExpansion (h : PSpans p x) :
    Surjective (PBasis.pExpansion p x) := h

namespace PBasis

variable (h : PBasis p x)

lemma injective_pExpansion (h : PBasis p x) : Injective (pExpansion p x) := h.1

lemma surjective_pExpansion (h : PBasis p x) : Surjective (pExpansion p x) := h.2

/-- Cartier coefficients (inverse to `pExpansion`). -/
def coeff (h : PBasis p x) (r : R) : PIndex p ι →₀ R :=
  (Equiv.ofBijective _ h).symm r

@[simp] lemma coeff_pExpansion (c : PIndex p ι →₀ R) :
    h.coeff (pExpansion p x c) = c :=
  (Equiv.ofBijective _ h).symm_apply_apply _

@[simp] lemma pExpansion_coeff (r : R) :
    pExpansion p x (h.coeff r) = r :=
  (Equiv.ofBijective _ h).apply_symm_apply _

lemma coeff_injective : Injective h.coeff :=
  (Equiv.ofBijective _ h).symm.injective

lemma coeff_eq_iff (r : R) (c : PIndex p ι →₀ R) :
    h.coeff r = c ↔ r = pExpansion p x c :=
  (Equiv.ofBijective _ h).symm_apply_eq

end PBasis

end

/-! ## Basic p-expansion identities -/

section

open Function
open PBasis

variable {p : ℕ} {ι κ : Type*}

namespace PIndex

/-- Index of a single power. -/
def single (i : ι) (n : ℕ) (hn : n < p) : PIndex p ι where
  val := Finsupp.single i n
  isLt := by
    classical
    intro j
    rw [Finsupp.single_apply]
    split
    · exact hn
    · exact Nat.zero_lt_of_lt hn

@[simp] lemma val_single (i : ι) (n : ℕ) (hn : n < p) :
    (single i n hn).val = Finsupp.single i n := rfl

/-- Index of a variable. -/
def unit (p : ℕ) [Fact (1 < p)] (i : ι) : PIndex p ι :=
  single i 1 Fact.out

@[simp] lemma val_unit (p : ℕ) [Fact (1 < p)] (i : ι) :
    (unit p i).val = Finsupp.single i 1 := rfl

lemma unit_injective (p : ℕ) [Fact (1 < p)] :
    Injective (unit p : ι → _) := by
  classical
  intro i j h
  by_contra hn
  have := congrArg (fun e : PIndex p ι => e j) h
  simp only [val_unit, Finsupp.single_apply, ite_eq_right hn, ite_true, Nat.zero_ne_one] at this

end PIndex

namespace PBasis

section Monomial

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

@[simp] lemma powMonomial_zero (x : ι → M) : powMonomial x 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] lemma powMonomial_single (x : ι → M) (i : ι) (n : ℕ) :
    powMonomial x (Finsupp.single i n) = x i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

lemma powMonomial_add (x : ι → M) (e f : ι →₀ ℕ) :
    powMonomial x (e + f) = powMonomial x e * powMonomial x f :=
  Finsupp.prod_add_index' (fun i => pow_zero (x i)) (fun i => pow_add (x i))

lemma powMonomial_nsmul (x : ι → M) (n : ℕ) (e : ι →₀ ℕ) :
    powMonomial x (n • e) = powMonomial x e ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, powMonomial_add, ih, pow_succ]

lemma map_powMonomial {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F)
    (x : ι → M) (e : ι →₀ ℕ) :
    f (powMonomial x e) = powMonomial (fun i => f (x i)) e := by
  simp only [powMonomial, map_finsuppProd, map_pow]

@[simp] lemma one_powMonomial (e : ι →₀ ℕ) : powMonomial (1 : ι → M) e = 1 := by
  simp [powMonomial]

lemma mul_powMonomial (x y : ι → M) (e : ι →₀ ℕ) :
    powMonomial (x * y) e = powMonomial x e * powMonomial y e := by
  simp only [powMonomial, Pi.mul_apply, mul_pow, Finsupp.prod_mul]

lemma pow_powMonomial (x : ι → M) (n : ℕ) (e : ι →₀ ℕ) :
    powMonomial (x ^ n) e = powMonomial x e ^ n :=
  (map_powMonomial (powMonoidHom n) x e).symm

lemma powMonomial_embDomain (x : ι → M) (j : κ ↪ ι) (e : κ →₀ ℕ) :
    powMonomial x (e.embDomain j) = powMonomial (x ∘ j) e :=
  Finsupp.prod_embDomain

lemma powMonomial_congr {x y : ι → M} {e : ι →₀ ℕ}
    (h : ∀ i ∈ e.support, x i = y i) : powMonomial x e = powMonomial y e :=
  Finsupp.prod_congr fun i hi => congrArg (· ^ e i) (h i hi)

lemma powMonomial_fintype [Fintype ι] (x : ι → M) (e : ι →₀ ℕ) :
    powMonomial x e = ∏ i, x i ^ e i :=
  Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))

end Monomial

lemma powMonomial_ne_zero {R : Type*} [CommRing R] [IsDomain R] {x : ι → R}
    (hx : ∀ i, x i ≠ 0) (e : ι →₀ ℕ) : powMonomial x e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

end PBasis

variable {R S : Type*} [CommRing R] [CommRing S]

namespace PBasis

@[simp] lemma pExpansion_zero (p : ℕ) (x : ι → R) : pExpansion p x 0 = 0 :=
  Finsupp.sum_zero_index

@[simp] lemma coeff_zero {x : ι → R} (h : PBasis p x) : h.coeff 0 = 0 :=
  (h.coeff_eq_iff _ _).mpr (pExpansion_zero _ _).symm

section
variable (p : ℕ) [NeZero p] (x : ι → R)

@[simp] lemma pExpansion_single (e : PIndex p ι) (r : R) :
    pExpansion p x (Finsupp.single e r) = r ^ p * powMonomial x e :=
  Finsupp.sum_single_index (by simp only [zero_pow (NeZero.ne p), zero_mul])

lemma pExpansion_smul (r : R) (c : PIndex p ι →₀ R) :
    pExpansion p x (r • c) = r ^ p * pExpansion p x c := by
  have : r • c = c.mapRange (r * ·) (mul_zero r) := by ext; rfl
  rw [this, pExpansion, Finsupp.sum_mapRange_index]
  · simp only [mul_pow, mul_assoc, pExpansion, Finsupp.sum, Finset.mul_sum]
  · intro
    rw [zero_pow (NeZero.ne p), zero_mul]

lemma pExpansion_fintype [Fintype (PIndex p ι)] (c : PIndex p ι →₀ R) :
    pExpansion p x c = ∑ e, c e ^ p * powMonomial x e :=
  Finsupp.sum_fintype _ _ (fun _ => by rw [zero_pow (NeZero.ne p), zero_mul])

variable [IsFrobeniusExponent R p]

lemma pExpansion_add (a b : PIndex p ι →₀ R) :
    pExpansion p x (a + b) = pExpansion p x a + pExpansion p x b :=
  Finsupp.sum_add_index'
    (fun _ => by rw [zero_pow (NeZero.ne p), zero_mul])
    (fun _ _ _ => by rw [IsFrobeniusExponent.add_pow, add_mul])

/-- Additive form of `pExpansion`. -/
def pExpansionHom : (PIndex p ι →₀ R) →+ R where
  toFun := pExpansion p x
  map_zero' := pExpansion_zero _ _
  map_add' := pExpansion_add _ _

lemma pExpansionHom_apply (c : PIndex p ι →₀ R) : pExpansionHom p x c = pExpansion p x c := rfl

lemma pExpansion_neg (c : PIndex p ι →₀ R) :
    pExpansion p x (-c) = -pExpansion p x c :=
  map_neg (pExpansionHom p x) _

lemma pExpansion_sub (a b : PIndex p ι →₀ R) :
    pExpansion p x (a - b) = pExpansion p x a - pExpansion p x b :=
  map_sub (pExpansionHom p x) _ _

lemma pExpansion_sum (s : Finset κ) (c : κ → PIndex p ι →₀ R) :
    pExpansion p x (∑ i ∈ s, c i) = ∑ i ∈ s, pExpansion p x (c i) :=
  map_sum (pExpansionHom p x) _ _

lemma pExpansion_finsuppSum {A : Type*} [Zero A] (s : κ →₀ A) (c : κ → A → PIndex p ι →₀ R) :
    pExpansion p x (s.sum c) = s.sum (fun i a => pExpansion p x (c i a)) :=
  map_finsuppSum (pExpansionHom p x) _ _

end

end PBasis

variable {x : ι → R}

lemma PIndependent.pExpansion_eq_zero (h : PIndependent p x) (c : PIndex p ι →₀ R) :
    PBasis.pExpansion p x c = 0 ↔ c = 0 := by
  rw [← PBasis.pExpansion_zero p x, h.injective_pExpansion.eq_iff]

lemma pIndependent_iff (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) :
    PIndependent p x ↔ ∀ c, PBasis.pExpansion p x c = 0 → c = 0 := by
  constructor
  · exact fun h c => (h.pExpansion_eq_zero c).mp
  · intro h a b hab
    exact sub_eq_zero.mp (h (a - b) (by rw [PBasis.pExpansion_sub, hab, sub_self]))

namespace PBasis

section
variable [NeZero p]

lemma coeff_pow_mul (h : PBasis p x) (a r : R) :
    h.coeff (a ^ p * r) = a • h.coeff r :=
  (h.coeff_eq_iff _ _).mpr (by rw [pExpansion_smul, pExpansion_coeff])

lemma coeff_pow_mul_powMonomial (h : PBasis p x) (a : R) (e : PIndex p ι) :
    h.coeff (a ^ p * powMonomial x e) = Finsupp.single e a :=
  (h.coeff_eq_iff _ _).mpr (pExpansion_single ..).symm

lemma coeff_powMonomial (h : PBasis p x) (e : PIndex p ι) :
    h.coeff (powMonomial x e) = Finsupp.single e 1 := by
  simpa only [one_pow, one_mul] using h.coeff_pow_mul_powMonomial 1 e

lemma coeff_one (h : PBasis p x) : h.coeff 1 = Finsupp.single 0 1 := by
  simpa only [PIndex.val_zero, powMonomial_zero] using h.coeff_powMonomial 0

lemma coeff_pow (h : PBasis p x) (r : R) : h.coeff (r ^ p) = Finsupp.single 0 r := by
  simpa only [PIndex.val_zero, powMonomial_zero, mul_one] using h.coeff_pow_mul_powMonomial r 0

variable [IsFrobeniusExponent R p]

lemma coeff_add (h : PBasis p x) (a b : R) :
    h.coeff (a + b) = h.coeff a + h.coeff b :=
  (h.coeff_eq_iff _ _).mpr (by rw [pExpansion_add, pExpansion_coeff, pExpansion_coeff])

/-- Cartier decomposition as an additive isomorphism. -/
def coeffEquiv (h : PBasis p x) : R ≃+ (PIndex p ι →₀ R) where
  toFun := h.coeff
  invFun := pExpansion p x
  left_inv := h.pExpansion_coeff
  right_inv := h.coeff_pExpansion
  map_add' := h.coeff_add

lemma coeff_neg (h : PBasis p x) (a : R) :
    h.coeff (-a) = -h.coeff a :=
  map_neg h.coeffEquiv _

lemma coeff_sub (h : PBasis p x) (a b : R) :
    h.coeff (a - b) = h.coeff a - h.coeff b :=
  map_sub h.coeffEquiv _ _

lemma coeff_sum (h : PBasis p x) (s : Finset κ) (a : κ → R) :
    h.coeff (∑ j ∈ s, a j) = ∑ j ∈ s, h.coeff (a j) :=
  map_sum h.coeffEquiv _ _

lemma coeff_finsuppSum (h : PBasis p x) {A : Type*} [Zero A] (s : κ →₀ A) (b : κ → A → R) :
    h.coeff (s.sum b) = s.sum (fun i a => h.coeff (b i a)) :=
  map_finsuppSum h.coeffEquiv _ _

end

lemma coeff_self [Fact (1 < p)] (h : PBasis p x) (i : ι) :
    h.coeff (x i) = Finsupp.single (PIndex.unit p i) 1 := by
  simpa only [PIndex.val_unit, powMonomial_single, pow_one] using h.coeff_powMonomial (PIndex.unit p i)

end PBasis

namespace PIndependent

lemma pow_injective [NeZero p] (h : PIndependent p x) :
    Injective (fun a : R => a ^ p) := by
  intro a b hab
  change a ^ p = b ^ p at hab
  have hs : (Finsupp.single 0 a : PIndex p ι →₀ R) = Finsupp.single 0 b :=
    h (by rw [PBasis.pExpansion_single, PBasis.pExpansion_single, hab])
  simpa only [Finsupp.single_eq_same] using DFunLike.congr_fun hs 0

lemma isReduced [Fact (1 < p)] (h : PIndependent p x) :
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

variable [Nontrivial R]

lemma powMonomial_injective [NeZero p] (h : PIndependent p x) :
    Injective (fun e : PIndex p ι => PBasis.powMonomial x e) := by
  classical
  intro i j hij
  change PBasis.powMonomial x i = PBasis.powMonomial x j at hij
  have hs : Finsupp.single i (1 : R) = Finsupp.single j 1 :=
    h (by rw [PBasis.pExpansion_single, PBasis.pExpansion_single, hij])
  by_contra ne
  have := DFunLike.congr_fun hs j
  simp only [Finsupp.single_apply, ite_eq_right ne, ite_true, zero_ne_one] at this

lemma powMonomial_ne_zero [NeZero p] (h : PIndependent p x) (e : PIndex p ι) :
    PBasis.powMonomial x e ≠ 0 := by
  intro he
  have hs : Finsupp.single e (1 : R) = 0 :=
    h (by rw [PBasis.pExpansion_single, he, mul_zero, PBasis.pExpansion_zero])
  have := DFunLike.congr_fun hs e
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at this

variable [Fact (1 < p)]

lemma injective (h : PIndependent p x) : Injective x :=
  fun _ _ he => PIndex.unit_injective p (h.powMonomial_injective (by simpa using he))

lemma ne_zero (h : PIndependent p x) (i : ι) : x i ≠ 0 := by
  simpa using h.powMonomial_ne_zero (PIndex.unit p i)

end PIndependent

lemma PBasis.isReduced [Fact (1 < p)] (h : PBasis p x) : IsReduced R :=
  h.independent.isReduced

section map

variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

lemma PBasis.map_pExpansion (f : F) (p : ℕ) [NeZero p] (x : ι → R) (c : PIndex p ι →₀ R) :
    f (PBasis.pExpansion p x c) =
      PBasis.pExpansion p (fun i => f (x i)) (c.mapRange f (map_zero f)) := by
  rw [PBasis.pExpansion, PBasis.pExpansion, map_finsuppSum, Finsupp.sum_mapRange_index]
  · simp only [map_mul, map_pow, PBasis.map_powMonomial]
  · intro
    rw [zero_pow (NeZero.ne p), zero_mul]

variable [NeZero p]

lemma PBasis.coeff_map (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (a : R) :
    hy.coeff (f a) = (hx.coeff a).mapRange f (map_zero f) :=
  (hy.coeff_eq_iff _ _).mpr (by rw [← PBasis.map_pExpansion, hx.pExpansion_coeff])

lemma PBasis.map_coeff (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (a : R)
    (e : PIndex p ι) : f (hx.coeff a e) = hy.coeff (f a) e := by
  exact DFunLike.congr_fun (hx.coeff_map f hy a).symm e

lemma PIndependent.of_map (f : F) (hy : PIndependent p (fun i => f (x i))) (hf : Injective f) :
    PIndependent p x := by
  intro a b hab
  have h := congrArg f hab
  rw [PBasis.map_pExpansion, PBasis.map_pExpansion] at h
  exact Finsupp.ext fun i => hf (DFunLike.congr_fun (hy h) i)

lemma PSpans.map (hx : PSpans p x) (f : F) (hf : Surjective f) :
    PSpans p (fun i => f (x i)) := by
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨c, rfl⟩ := hx r
  exact ⟨_, (PBasis.map_pExpansion f p x c).symm⟩

lemma PIndependent.map (hx : PIndependent p x) (f : F) (hf : Bijective f) :
    PIndependent p (fun i => f (x i)) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 a
  obtain ⟨b, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 b
  rw [← PBasis.map_pExpansion, ← PBasis.map_pExpansion] at hab
  rw [hx (hf.1 hab)]

lemma PSpans.of_map (f : F) (hy : PSpans p (fun i => f (x i))) (hf : Bijective f) :
    PSpans p x := by
  intro a
  obtain ⟨c, hc⟩ := hy (f a)
  obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective f (map_zero f) hf.2 c
  exact ⟨c, hf.1 (by rw [PBasis.map_pExpansion, hc])⟩

lemma PBasis.map (hx : PBasis p x) (f : F) (hf : Bijective f) :
    PBasis p (fun i => f (x i)) :=
  ⟨hx.independent.map f hf, hx.spans.map f hf.2⟩

lemma PBasis.of_map (f : F) (hy : PBasis p (fun i => f (x i))) (hf : Bijective f) :
    PBasis p x :=
  ⟨hy.independent.of_map f hf.1, hy.spans.of_map f hf⟩

end map

/-- To check a property of ring elements when a p-spanning family is given. -/
@[elab_as_elim]
lemma PSpans.induction {C : R → Prop} (h : PSpans p x) (a : R)
    (zero : C 0)
    (add : ∀ a b, C a → C b → C (a + b))
    (monomial : ∀ (e : PIndex p ι) a, C (a ^ p * PBasis.powMonomial x e)) : C a := by
  obtain ⟨c, rfl⟩ := h a
  exact Finset.sum_induction _ C (fun a b => add a b) zero (fun _ _ => monomial _ _)

end

end OAI.RingTheory.Frobenius
