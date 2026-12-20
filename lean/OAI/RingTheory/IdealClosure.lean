module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Colon

/-!
# Integral closure of ideals and eventual saturation

Nonzero principal ideals of a normal domain are integrally closed.
Integral closedness is preserved under localization. In a noetherian
domain, membership in high powers can be tested after multiplication
by powers of individual generators.
-/

namespace OAI.RingTheory

@[expose] public section
variable {R : Type*} [CommRing R]

/-- `x` is integral over `I` if it satisfies a monic equation of some degree `n`,
with coefficient of degree `i` in `I^(n-i)`. -/
def IntegralOverIdeal (I : Ideal R) (x : R) : Prop :=
  ∃ (n : ℕ) (c : ℕ → R), 0 < n ∧ (∀ i < n, c i ∈ I ^ (n - i)) ∧
    x ^ n + ∑ i ∈ Finset.range n, c i * x ^ i = 0

/-- `I` is integrally closed in `R`. -/
def IsIntegrallyClosedIdeal (I : Ideal R) : Prop :=
  ∀ x, IntegralOverIdeal I x → x ∈ I

end

open Ideal Finset

variable {R S : Type*} [CommRing R] [CommRing S]

-- Homogeneity of the integral equation.
private lemma scale {n : ℕ} {x : R} {c : ℕ → R}
    (hx : x ^ n + ∑ i ∈ range n, c i * x ^ i = 0)
    (u : R) (d : ℕ → R) (hd : ∀ i < n, d i = u ^ (n - i) * c i) :
    (u * x) ^ n + ∑ i ∈ range n, d i * (u * x) ^ i = 0 := by
  rw [mul_pow]
  convert congrArg (u ^ n * ·) hx using 1
  · rw [mul_add, mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at hi
    rw [mul_pow, hd _ hi, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi.le]
  · rw [mul_zero]

public lemma IntegralOverIdeal.map_le {x : R} {I : Ideal R} {J : Ideal S}
    (hx : IntegralOverIdeal I x) (f : R →+* S) (h : I.map f ≤ J) :
    IntegralOverIdeal J (f x) := by
  obtain ⟨n, c, hn, hc, e⟩ := hx
  refine ⟨n, fun i => f (c i), hn, ?_, ?_⟩
  · intro i hi
    have h' := Ideal.mem_map_of_mem f (hc i hi)
    rw [Ideal.map_pow] at h'
    exact pow_le_pow_left' h _ h'
  · simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg f e

public lemma IsIntegrallyClosedIdeal.map_equiv {I : Ideal R}
    (hI : IsIntegrallyClosedIdeal I) (e : R ≃+* S) :
    IsIntegrallyClosedIdeal (I.map e) := by
  intro y hy
  rw [← Ideal.symm_apply_mem_of_equiv_iff]
  exact hI _ (hy.map_le e.symm.toRingHom (Ideal.map_of_equiv e).le)

open Polynomial in
private lemma isIntegral_of_eq [Algebra R S] (x : S) (n : ℕ) (c : ℕ → R)
    (e : x ^ n + ∑ i ∈ range n, algebraMap R S (c i) * x ^ i = 0) :
    IsIntegral R x := by
  refine ⟨X ^ n + ∑ i ∈ range n, C (c i) * X ^ i, monic_X_pow_add ?_, ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).mpr ?_)
    · simp
    · intro i hi
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hi))
  · simpa [← aeval_def] using e

/-- Nonzero principal ideals in a normal domain are integrally closed. -/
public lemma integrallyClosed_principal [IsDomain R] [IsIntegrallyClosed R] {a : R} (ha : a ≠ 0) :
    IsIntegrallyClosedIdeal (span {a}) := by
  rintro x ⟨n, c, _, hc, e⟩
  have (i : ℕ) : ∃ d, i < n → c i = a ^ (n - i) * d := by
    by_cases hi : i < n
    · obtain h := hc i hi
      rw [span_singleton_pow, mem_span_singleton] at h
      exact ⟨_, fun _ => h.choose_spec⟩
    exact ⟨0, fun hi' => (hi hi').elim⟩
  choose d hd using this
  -- Divide the equation by `a ^ n` in the fraction field; the monic equation shows
  -- `x/a` is integral over the ring, hence belongs to it.
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective ..
  have hfa : f a ≠ 0 := (map_ne_zero_iff f hf).mpr ha
  have ht : IsIntegral R ((f a)⁻¹ * f x) := by
    refine isIntegral_of_eq _ n d (scale (c := fun i => f (c i)) ?_ _ _ ?_)
    · simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg f e
    · intro i hi
      change f (d i) = ((f a)⁻¹) ^ (n - i) * f (c i)
      rw [hd i hi, map_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hfa)]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  change f b = _ at hb
  exact mem_span_singleton.mpr ⟨b, hf (by rw [map_mul, hb, mul_inv_cancel_left₀ hfa])⟩

/-- Integral closedness of an ideal in a domain localizes. -/
public lemma IsIntegrallyClosedIdeal.localization [IsDomain R] [Nontrivial S] [Algebra R S]
    {I : Ideal R} (hI : IsIntegrallyClosedIdeal I) (M : Submonoid R) [IsLocalization M S] :
    IsIntegrallyClosedIdeal (I.map (algebraMap R S)) := by
  rintro x ⟨n, c, hn, hc, e⟩
  have hinj : Function.Injective (algebraMap R S) := by
    apply IsLocalization.injective S (M := M)
    apply le_nonZeroDivisors_of_noZeroDivisors
    intro h
    exact (IsLocalization.map_units S ⟨0, h⟩).ne_zero (map_zero _)
  -- Pick clearing denominators for all coefficients and for the root.
  have hcoeff (i : ℕ) :
      ∃ t : M, ∀ u : R, (t : R) ∣ u → i < n →
        ∃ y ∈ I ^ (n - i), algebraMap R S y = algebraMap R S u * c i := by
    by_cases hi : i < n
    · obtain h := hc i hi
      rw [← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff M] at h
      obtain ⟨⟨y, t⟩, h⟩ := h
      refine ⟨t, ?_⟩
      rintro _ ⟨v, rfl⟩ -
      refine ⟨v * y, mul_mem_left _ _ y.2, ?_⟩
      change c i * algebraMap R S (t : R) = algebraMap R S y at h
      rw [map_mul, ← h, map_mul]
      rw [mul_comm (c i), ← mul_assoc, mul_comm (algebraMap R S v) (algebraMap R S t)]
    · exact ⟨1, fun _ _ hi' => (hi hi').elim⟩
  choose t ht using hcoeff
  obtain ⟨⟨y₀, u₀⟩, h₀⟩ := IsLocalization.surj M x
  let v := ∏ i ∈ range n, t i
  let u := v * u₀
  let y := (v : R) * y₀
  have hy : algebraMap R S y = algebraMap R S u * x := by
    change x * algebraMap R S u₀ = algebraMap R S y₀ at h₀
    rw [show y = (v : R) * y₀ from rfl, show (u : R) = (v : R) * u₀ from rfl]
    rw [map_mul, ← h₀, map_mul]
    rw [mul_comm x, ← mul_assoc]
  have (i : ℕ) : ∃ d, i < n → d ∈ I ^ (n - i) ∧
      algebraMap R S d = (algebraMap R S u) ^ (n - i) * c i := by
    rw [← map_pow]
    by_cases hi : i < n
    · have h : t i ∣ u := dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_range.mpr hi)) _
      have h' : (t i : R) ∣ (u : R) ^ (n - i) :=
        (map_dvd M.subtype h).trans (dvd_pow_self _ (by omega))
      exact (ht i _ h' hi).imp fun _ hd _ => hd
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose d hd using this
  -- Thus `y = u * x` is integral over `I`.
  have ymem : y ∈ I := by
    apply hI
    refine ⟨n, d, hn, fun i hi => (hd i hi).1, hinj ?_⟩
    simp only [map_add, map_pow, map_sum, map_mul, map_zero, hy]
    exact scale e _ _ (fun i hi => (hd i hi).2)
  exact (IsLocalization.mem_map_algebraMap_iff M _).mpr
    ⟨(⟨y, ymem⟩, u), by rw [mul_comm]; exact hy.symm⟩

private lemma le_colon_iff {I J K : Ideal R} : J ≤ K.colon I ↔ J * I ≤ K := by
  rw [mul_le]
  exact ⟨fun h _ hr => Submodule.mem_colon.mp (h hr),
    fun h _ hr => Submodule.mem_colon.mpr (h _ hr)⟩

/-- Sections of a high twist on the blowup agree with power-filtration pieces,
in pure ideal form. Namely, if `x * g ^ n ∈ I ^ (d + n)` for each `g` of some generating
set of `I` and some `n` depending on `g`, then `x ∈ I ^ d`.

First we prove `K d := (I ^ (d + 1) : I) ≤ I ^ d` by stabilizing the filtration `K`
after multiplication by a nonzero element of `I`. Then we remove the exponents on
the `g` by Noetherian induction on the ideal `(I ^ (d + 1) : x)`. -/
public theorem eventually_mem_pow_of_generators [IsNoetherianRing R] [IsDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ N, ∀ (S : Set R), span S = I → ∀ d ≥ N, ∀ x : R,
      (∀ g ∈ S, ∃ n : ℕ, g ^ n * x ∈ I ^ (d + n)) → x ∈ I ^ d := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let K (d : ℕ) := (I ^ (d + 1)).colon I
  have colon (d : ℕ) : K d * I ≤ I ^ (d + 1) := le_colon_iff.mp le_rfl
  let F : I.Filtration R :=
    { N := fun d => K d * span {a}
      mono := fun _ => mul_le_mul_left
        (Submodule.colon_mono (pow_le_pow_right (Nat.le_succ _)) Set.Subset.rfl) _
      smul_le := fun d => by
        change I * (_ * _) ≤ _ * _
        rw [← mul_assoc]
        refine mul_le_mul_left (le_colon_iff.mpr ?_) _
        rw [mul_assoc, pow_succ' I (d + 1)]
        exact mul_le_mul_right (colon _) _ }
  have st : F.Stable := by
    apply (I.stableFiltration_stable I).of_le
    intro d
    change K d * span {a} ≤ I ^ d * I
    rw [← pow_succ]
    exact (mul_le_mul_right (I.span_singleton_le_iff_mem.mpr ha) _).trans (colon d)
  obtain ⟨d₀, hd₀⟩ := st
  have le (d : ℕ) (hd : d₀ + 1 ≤ d) : K d ≤ I ^ d := by
    cases d with
    | zero => omega
    | succ d =>
      have eq := hd₀ d (by omega)
      change I * (K d * span {a}) = K (d + 1) * span {a} at eq
      rw [← mul_assoc, span_singleton_mul_left_inj ha0] at eq
      rw [← eq, mul_comm]
      exact colon d
  refine ⟨d₀ + 1, fun S hS d hd x hx => ?_⟩
  induction hJ : (I ^ (d + 1)).colon {x} using WellFoundedGT.induction generalizing d x with
  | ind J ih =>
    subst J
    apply le d hd
    apply Submodule.mem_colon.mpr
    suffices I ≤ (I ^ (d + 1)).colon {x} from fun s hs => by
      rw [smul_eq_mul, mul_comm]
      exact Submodule.mem_colon_singleton.mp (this hs)
    apply hS.ge.trans
    rw [span_le]
    intro g hg
    have hgI := span_le.mp hS.le hg
    by_contra h
    obtain ⟨n, hn⟩ := hx g hg
    induction n with
    | zero =>
      rw [pow_zero, one_mul, add_zero] at hn
      apply h
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, pow_succ']
      exact mul_mem_mul hgI hn
    | succ n hrec =>
      -- Strip one power of `g` using the outer induction hypothesis for `g ^ n * x`.
      -- Its colon ideal in (shifted) degree `d + n` now contains `g`.
      apply hrec
      refine ih _ ?_ _ (by omega) _ ?_ rfl
      · apply lt_of_le_not_ge
        · intro y hy
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_left_comm,
            add_comm d n, add_assoc, pow_add]
          exact mul_mem_mul (pow_mem_pow hgI _) (Submodule.mem_colon_singleton.mp hy)
        · intro hle
          apply h
          apply hle
          rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc, ← pow_succ']
          exact hn
      · intro f hf
        obtain ⟨k, hk⟩ := hx f hf
        refine ⟨k, ?_⟩
        rw [mul_left_comm, add_comm d n, add_assoc, pow_add]
        exact mul_mem_mul (pow_mem_pow hgI _) hk

end OAI.RingTheory
