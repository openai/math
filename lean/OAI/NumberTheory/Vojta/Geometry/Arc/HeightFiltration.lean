module

public import OAI.NumberTheory.Vojta.Geometry.Arc.FiltrationCriterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.ABC.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# Height filtration for ordinary arcs

Ordinary arcs and a harmonic-series determinant bound provide an elementary
replacement of the cotangent positivity input in [L]. Here we prove the key
filtration estimate (`vector`) for one arc test.

## Ordinary boundedness

Each fixed polynomial (after multiplication by a nonzero scalar) becomes integral
in local variables after allowing some power of `h`, uniform at all valuations.
This follows from the generators condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
open MvPolynomial

variable {F V : Type} [Field F]
variable {O : V → ValuationSubring F} {h : V → F}
variable {N r D : ℕ} {diag : V → Fin r → F}
namespace Test
variable (T : Test O h N r D diag)

/-- The local model: polynomials integral after substitution. -/
def lattice (v : V) : Subring (Poly N r F) :=
  Subring.comap (aeval (T.images v)).toRingHom
    (MvPolynomial.map (O v).subtype).range

lemma mem_lattice {v : V} {p} :
    p ∈ T.lattice v ↔ ∀ d, (aeval (T.images v) p).coeff d ∈ O v := by
  change aeval (T.images v) p ∈ Set.range (MvPolynomial.map (O v).subtype) ↔ _
  generalize (aeval (T.images v)) p = q
  constructor
  · rintro ⟨q, rfl⟩ d
    rw [coeff_map]
    exact Subtype.property _
  · intro H
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, H d⟩, rfl⟩

lemma c_mem {v : V} {x : F} (hx : x ∈ O v) : C x ∈ T.lattice v := by
  change aeval (T.images v) (C x) ∈ Set.range (MvPolynomial.map (O v).subtype)
  exact ⟨C ⟨x, hx⟩, by rw [map_C, aeval_C]; rfl⟩

def Bounded (p : Poly N r F) : Prop :=
  ∃ (e : ℕ) (c : F), c ≠ 0 ∧ ∀ v,
    h v ^ e * c ∈ O v ∧ C (h v ^ e * c) * p ∈ T.lattice v

lemma uniformlyBounded (s : Finset (Poly N r F)) (hs : ∀ p ∈ s, T.Bounded p) :
    ∃ (e : ℕ) (c : F), c ≠ 0 ∧ ∀ v,
      h v ^ e * c ∈ O v ∧ ∀ p ∈ s, C (h v ^ e * c) * p ∈ T.lattice v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, one_ne_zero, fun v => ⟨by simp, by simp⟩⟩
  | @insert p s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨a, c, nc, hc⟩ := hs.1
    obtain ⟨b, d, nd, hd⟩ := ih hs.2
    refine ⟨a+b, c*d, mul_ne_zero nc nd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm, map_mul, Finset.forall_mem_insert]
    refine ⟨mul_mem (hc v).1 (hd v).1, ?_, ?_⟩
    · rw [mul_comm (C _), mul_assoc]
      exact mul_mem (T.c_mem (hd v).1) (hc v).2
    · intro q hq
      rw [mul_assoc]
      exact mul_mem (T.c_mem (hc v).1) ((hd v).2 q hq)

variable (B : Budget O h)

include B in
private lemma bounded_c (x : F) : T.Bounded (C x) := by
  obtain ⟨e, c, hc, hx⟩ := B.big x
  refine ⟨e, c, hc, fun v => ⟨(hx v).1, ?_⟩⟩
  rw [← map_mul]
  exact T.c_mem (hx v).2

private def boundedAlgebra (B : Budget O h) : Subalgebra F (Poly N r F) where
  carrier := {p | T.Bounded p}
  one_mem' := by change T.Bounded _; simpa only [map_one] using T.bounded_c B 1
  zero_mem' := by change T.Bounded _; simpa only [map_zero] using T.bounded_c B 0
  algebraMap_mem' x := T.bounded_c B x
  add_mem' {x y} hx hy := by
    classical
    obtain ⟨e, c, hc, H⟩ := T.uniformlyBounded {x, y} (by simpa using And.intro hx hy)
    refine ⟨e, c, hc, fun v => ⟨(H v).1, ?_⟩⟩
    rw [mul_add]
    exact add_mem ((H v).2 _ (by simp)) ((H v).2 _ (by simp))
  mul_mem' := by
    rintro x y ⟨a, c, hc, hx⟩ ⟨b, d, hd, hy⟩
    refine ⟨a+b, c*d, mul_ne_zero hc hd, fun v => ?_⟩
    rw [pow_add, mul_mul_mul_comm, map_mul, mul_mul_mul_comm (C _)]
    exact ⟨mul_mem (hx v).1 (hy v).1, mul_mem (hx v).2 (hy v).2⟩

lemma coords_mem (i : T.ι) (n : ℕ) (hn : n ≤ N) (v : V) :
    C (h v ^ 1) * T.coords i n ∈ T.lattice v := by
  simpa only [mem_lattice, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, pow_one]
    using T.coords_cost i n hn v

include B in
lemma bounded (p : Poly N r F) : T.Bounded p := by
  change p ∈ T.boundedAlgebra B
  induction p using MvPolynomial.induction_on with
  | C c => exact T.bounded_c B c
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha =>
    refine mul_mem ha (T.generates (T.boundedAlgebra B) (fun j n hn => ?_) i)
    refine ⟨1, 1, one_ne_zero, fun v => ?_⟩
    rw [mul_one]
    exact ⟨pow_mem (B.integral v) _, T.coords_mem _ _ hn v⟩

/-!
## Cutting the arc cone

On each graded component we must find just **one** positive-weight function, not
identically zero, of low cost per unit weight. High arc coefficients qualify. If
they all vanish on the component, take a common geometric root of the boundary
coordinates. Positive powers of the reciprocal of the root are integral everywhere.
Project and clear denominators, then use the root recurrence to see we get elements of
unbounded weights at bounded cost.

"Integral" here means for the local structures obtained by our substitutions (or their
images in the quotient); the informal claim about the powers is made precise directly by
the projection argument and doesn't need a notion of extended local structure on field
extensions or normalizations. Importantly, the root argument works for a root which is a
basepoint (all coordinates vanish), too.
-/

lemma arc_hom {E : Type} [Field E] [IsAlgClosed E] (f : Poly N r F →+* E)
    (a : Fin N × Fin r) (ha : f (X a) ≠ 0)
    (high : ∀ i n, n ≤ N → N < D * n → f (T.coords i n) = 0) :
    ∃ t : E, ∀ i ∈ T.boundary, ∑ n ∈ Finset.range (N+1), f (T.coords i n) * t ^ n = 0 := by
  let := (f.comp C).toAlgebra
  let g : Poly N r F →ₐ[F] E := {f with commutes' := fun _ => rfl}
  have nx : g ∘ X ≠ 0 := fun e => ha (congrFun e a)
  have H := T.arc E _ nx
  rw [← aeval_unique g] at H
  exact H high

attribute [local instance] MvPolynomial.weightedGradedAlgebra

local notation "R" => Poly N r F
local notation "H" => weightedHomogeneousSubmodule F (wt (N := N) (r := r))
local notation "pr" => weightedHomogeneousComponent wt

lemma component_mul {i : ℕ} {p : R} (hp : p ∈ H i) (q : R) (n : ℕ) :
    pr n (p * q) = p * (if i ≤ n then pr (n-i) q else 0) := by
  rw [mul_ite, mul_zero]
  simp only [← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem H n hp

lemma lattice_component {v : V} {p} (hp : p ∈ T.lattice v) (n : ℕ) :
    pr n p ∈ T.lattice v := by
  have comm (q : R) : aeval (T.images v) (pr n q) = pr n (aeval (T.images v) q) := by
    let g : H →+*ᵍ H := ⟨(aeval (T.images v)).toRingHom,
      fun h => OAI.NumberTheory.ABC.Homogeneous.aeval h (T.images_hom v)⟩
    simp only [← weightedDecomposition.decompose'_apply]
    exact g.map_directSumDecompose H H
  rw [T.mem_lattice] at *
  intro d
  rw [comm, coeff_weightedHomogeneousComponent]
  split_ifs
  · exact hp d
  · exact zero_mem _

private lemma projected_powers {K L : Type} [Field K] [Field L] [Algebra K L]
    {u : L} (hu : IsAlgebraic K u) (nu : u ≠ 0) :
    ∃ π : L →ₗ[K] K, ∀ b : ℕ, ∃ m ≥ b, π (u^m) ≠ 0 := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨π, fun b => ?_⟩
  by_contra! z
  have mem : (u^b)⁻¹ ∈ Algebra.adjoin K {u} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hu]
    exact show (u^b)⁻¹ ∈ IntermediateField.adjoin K {u}
      from inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self K u) _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨p, hp⟩ := mem
  have vanish (q : Polynomial K) : π (Polynomial.aeval u q * u^b) = 0 := by
    induction q using Polynomial.induction_on' with
    | add _ _ ih jh => rw [map_add, add_mul, map_add, ih, jh, zero_add]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, mul_assoc, ← pow_add, ← Algebra.smul_def, map_smul,
        z _ (Nat.le_add_left ..), smul_zero]
  specialize vanish p
  have e : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  change Polynomial.aeval u p = _ at hp
  rw [hp, inv_mul_cancel₀ (pow_ne_zero _ nu), e] at vanish
  exact one_ne_zero vanish

private lemma root_data {K : Type} [Field K]
    (f : R →+* K) (a : Fin N × Fin r) (ha : f (X a) ≠ 0) (v₀ : V)
    (high : ∀ i n, n ≤ N → N < D * n → f (T.coords i n) = 0) :
    ∃ t : AlgebraicClosure K, t ≠ 0 ∧ ∀ v : V,
      ∃ p : ℕ → R, (∀ i < N, p i ∈ H (i+1) ∧ p i ∈ T.lattice v) ∧
        ∑ i ∈ Finset.range N, algebraMap K (AlgebraicClosure K) (f (p i)) * t^(i+1) = 1 := by
  let g := (algebraMap K (AlgebraicClosure K)).comp f
  obtain ⟨t, ht⟩ := T.arc_hom g a ((map_ne_zero (algebraMap K _)).mpr ha)
    (fun i n hn pn => by simp [g, high i n hn pn])
  refine ⟨t, ?_, ?_⟩
  · rintro rfl
    obtain ⟨i, hi, b, hb, eq, -⟩ := T.coords_local v₀
    have e := ht i hi
    rw [Finset.sum_range_succ', pow_zero, mul_one, eq,
      Finset.sum_eq_zero (by simp), zero_add] at e
    exact (map_ne_zero (g.comp C)).mpr hb e
  intro v
  obtain ⟨i, hi, b, hb, eq, L⟩ := T.coords_local v
  refine ⟨fun j => -(C b⁻¹ * T.coords i (j+1)), fun j hj => ⟨?_, ?_⟩, ?_⟩
  · exact ((T.coords_hom i _ hj).C_mul _).neg
  · apply neg_mem
    rw [T.mem_lattice, map_mul, aeval_C]
    change ∀ _, (C _ * _).coeff _ ∈ _
    intro d
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    exact L _ hj d
  change (∑ j ∈ _, g _ * _) = _
  specialize ht i hi
  rw [Finset.sum_range_succ', eq, pow_zero, mul_one] at ht
  simp only [map_neg, map_mul, neg_mul, mul_assoc, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left ht, mul_neg, neg_neg, ← map_mul, ← map_mul,
    inv_mul_cancel₀ hb, map_one, map_one]

private lemma power_rec {K L : Type} [Field K] [Field L] [Algebra K L]
    (π : L →ₗ[K] K) {t : L} (ht : t ≠ 0) (u : ℕ → K)
    (hu : ∑ i ∈ Finset.range N, algebraMap K L (u i) * t^(i+1) = 1)
    {m : ℕ} (hm : N ≤ m) :
    π (t⁻¹ ^ m) = ∑ i ∈ Finset.range N, u i * π (t⁻¹ ^ (m-(i+1))) := by
  calc
    _ = π (1 * t⁻¹ ^ m) := by rw [one_mul]
    _ = _ := by
      rw [← hu, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
      congr 2
      have hi' : i+1 ≤ m := (Finset.mem_range.mp hi).trans_le hm
      exact (calc
        _ = t^(i+1) * t⁻¹ ^ ((i+1)+(m-(i+1))) := by rw [Nat.add_sub_cancel' hi']
        _ = _ := by rw [pow_add t⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul])

private lemma propagate {K : Type} [Field K] (f : R →+* K) (a : ℕ → K)
    (v : V) (w : R)
    (p : ℕ → R) (hp : ∀ i < N, p i ∈ H (i+1) ∧ p i ∈ T.lattice v)
    (recurr : ∀ m ≥ N, a m = ∑ i ∈ Finset.range N, f (p i) * a (m-(i+1)))
    (seed : ∀ m < N, ∃ q, f q = a m ∧ w*q ∈ T.lattice v)
    (m : ℕ) :
    ∃ q, f q = a m ∧ w*q ∈ T.lattice v ∧ ∀ n, n+N ≤ m → pr n q = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases lt_or_ge m N with hm | hm
    · obtain ⟨q, hq, hq'⟩ := seed m hm
      exact ⟨q, hq, hq', fun _ h => by omega⟩
    choose! q hq using ih
    refine ⟨∑ i ∈ Finset.range N, p i * q (m-(i+1)), ?_, ?_, ?_⟩
    · rw [map_sum, recurr m hm]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [map_mul, (hq _ (by simp at hi; omega)).1]
    · rw [Finset.mul_sum]
      refine sum_mem (fun i hi => ?_)
      rw [mul_left_comm]
      exact mul_mem (hp i (Finset.mem_range.mp hi)).2
        (hq _ (by simp at hi; omega)).2.1
    · intro n hn
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi := Finset.mem_range.mp hi
      rw [component_mul (hp i hi).1]
      split
      · rw [(hq _ (by omega)).2.2 _ (by omega), mul_zero]
      · exact mul_zero _

lemma c_mul_notMem {I : Ideal R} {p : R} {c : F}
    (hc : c ≠ 0) (hp : p ∉ I) : C c * p ∉ I := by
  intro hc'
  have t := I.mul_mem_left (C c⁻¹) hc'
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at t
  exact hp t

lemma c_mul_hom {p : R} {n : ℕ} (hp : p ∈ H n) (c : F) : C c * p ∈ H n :=
  IsWeightedHomogeneous.C_mul hp c

include B in
lemma cut [Nonempty V] (I : Ideal R) (hom : I.IsHomogeneous H)
    (prime : I.IsPrime) (a : Fin N × Fin r) (ha : X a ∉ I) :
    ∃ (n e : ℕ) (p : R), 0 < n ∧ N * e ≤ (D+1) * n ∧ p ∈ H n ∧ p ∉ I ∧
      ∀ v, ∃ q ∈ H n, q-p ∈ I ∧ C (h v ^ e) * q ∈ T.lattice v := by
  classical
  by_cases hi : ∃ i n, n ≤ N ∧ N < D*n ∧ T.coords i n ∉ I
  · obtain ⟨i, n, hn, hn', hn''⟩ := hi
    have m := T.coords_hom i n hn
    refine ⟨n, 1, _, Nat.pos_of_ne_zero ?_, by rw [add_mul]; omega, m, hn'',
      fun v => ⟨_, m, by rw [sub_self]; exact zero_mem _, T.coords_mem _ _ hn v⟩⟩
    rintro rfl; simp at hn'
  push Not at hi
  let v₀ : V := Classical.ofNonempty
  let K := FractionRing (R ⧸ I)
  let f := (algebraMap _ K).comp (Ideal.Quotient.mk I)
  have ker (p : R) : f p = 0 ↔ p ∈ I := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ K),
      Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨t, nt, pv⟩ := T.root_data f a (by exact fun h => ha ((ker _).mp h)) v₀
    (fun i n h h' => (ker _).mpr (hi i n h h'))
  obtain ⟨π, hπ⟩ := projected_powers (Algebra.IsAlgebraic.isAlgebraic («R» := K) t⁻¹)
    (inv_ne_zero nt)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (R ⧸ I)) (fun m : Fin N => π (t⁻¹ ^ m.val))

  let z := algebraMap _ K b.val
  have nz : z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr
    (nonZeroDivisors.ne_zero b.property)
  let u (m : ℕ) := π (t⁻¹ ^ m) * z
  have seed (m : Fin N) : ∃ q, f q = u m := by
    obtain ⟨q, hq⟩ := hb m
    rw [Algebra.smul_def, mul_comm] at hq
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨q, hq⟩
  choose seedPoly hseed using seed
  obtain ⟨e, c, nc, hc⟩ := T.uniformlyBounded (Finset.univ.image seedPoly)
    (fun p _ => T.bounded B p)
  obtain ⟨m, bm, hm⟩ := hπ (N*e+N)
  have loc (v : V) : ∃ q, f q = u m ∧ C (h v ^ e * c) * q ∈ T.lattice v ∧
      ∀ n, n + N ≤ m → pr n q = 0 := by
    obtain ⟨p, hp, hp'⟩ := pv v
    refine T.propagate f u v _ p hp ?_ ?_ m
    · intro j hj
      dsimp only [u]
      rw [power_rec π nt _ hp' hj, Finset.sum_mul]
      simp only [mul_assoc]
    · intro j hj
      exact ⟨_, hseed ⟨j, hj⟩, (hc v).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

  obtain ⟨p, hp, -, low⟩ := loc v₀
  have nn : p ∉ I := by
    rw [← ker, hp]; exact mul_ne_zero hm nz
  rw [mem_iff_weightedHomogeneousComponent_mem _ _ hom] at nn
  obtain ⟨n, hn⟩ := not_forall.mp nn
  have bn : N*e < n := by
    by_contra! h
    exact hn ((low n (by omega)).symm ▸ zero_mem I)
  refine ⟨n, e, C c * pr n p, by omega, by rw [add_mul, one_mul]; omega,
    c_mul_hom (weightedHomogeneousComponent_mem ..) c, c_mul_notMem nc hn, fun v => ?_⟩
  obtain ⟨q, hq, L, -⟩ := loc v
  refine ⟨C c * pr n q, c_mul_hom (weightedHomogeneousComponent_mem ..) c, ?_, ?_⟩
  · rw [← mul_sub, ← map_sub]
    apply I.mul_mem_left
    apply weightedHomogeneousComponent_mem_of_mem _ _ hom
    rw [← ker, map_sub, hq, hp, sub_self]
  · rw [← mul_assoc, ← map_mul, ← weightedHomogeneousComponent_C_mul]
    exact T.lattice_component L _

/-!
## Height filtration for ordinary arcs

The graded Noetherian step. Given any proper subspace of weight `n`, find a new
vector with a representative, modulo the subspace, integral in local variables
at cost `O(n/N) + O_N(1)` powers of `h`. Indeed, the same holds for a subspace
containing the weight-`n` part of a specified homogeneous ideal I — with proof by
descending induction on I. When I is prime cut using the cheap p from the previous
section; multiplication by p can be iterated at low cost per weight.
-/

local notation "G" => D+1

private def Enough (I : Ideal R) (n b : ℕ) : Prop :=
  ∀ U : Submodule F R, (∀ x ∈ H n, x ∈ I → x ∈ U) → ¬ H n ≤ U →
    ∃ p ∈ H n, p ∉ U ∧
      ∃ e, N*e ≤ (G)*n + b ∧
        ∀ v, ∃ q ∈ H n, q-p ∈ U ∧ C (h v ^ e) * q ∈ T.lattice v

private lemma step (I J : Ideal R) (hom : I.IsHomogeneous H) {p : R} {m : ℕ}
    (hp : p ∈ H m) (e : ℕ)
    (L : ∀ v, ∃ q ∈ H m, q-p ∈ I ∧ C (h v ^ e) * q ∈ T.lattice v)
    (ann : ∀ x ∈ J, p*x ∈ I) (n : ℕ) (b b₁ b₂ : ℕ)
    (hyp₁ : T.Enough (I ⊔ Ideal.span {p}) n b₁)
    (hyp₂ : ∀ k, n = m + k → T.Enough J k b₂)
    (hb₁ : b₁ ≤ b) (hb₂ : N*e + b₂ ≤ (G)*m + b) :
    T.Enough I n b := by
  intro U hU hn
  by_cases h : ∀ x ∈ H n, x ∈ I ⊔ Ideal.span {p} → x ∈ U
  · obtain ⟨x, g, nx, a, ha, Lx⟩ := hyp₁ U h hn
    exact ⟨x, g, nx, a, by omega, Lx⟩
  push Not at h
  obtain ⟨x, hx, hx', nx⟩ := h
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp hx'
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  let k := n-m
  have ny := hU _ (weightedHomogeneousComponent_mem ..)
    (weightedHomogeneousComponent_mem_of_mem _ _ hom hy n)
  have nw : pr n (p*w) ∉ U := by
    intro hw
    have g := U.add_mem ny hw
    rw [← map_add, h, weightedHomogeneousComponent_eq_self hx] at g
    exact nx g

  rw [component_mul hp] at nw
  split at nw
  case isFalse => simp at nw
  have nk : n = m+k := by dsimp [k]; omega
  let W := U.comap (LinearMap.mulLeft F p)
  have gr {a b : R} (ha : a ∈ H m) (hb : b ∈ H k) : a*b ∈ H n :=
    nk.symm ▸ SetLike.mul_mem_graded ha hb
  obtain ⟨s, gs, ns, d, hd, Ls⟩ := hyp₂ k nk W
    (fun t gt ht => hU _ (gr hp gt) (ann t ht))
    (fun le => nw (le (show pr k w ∈ H k from weightedHomogeneousComponent_mem ..)))
  refine ⟨p*s, gr hp gs, ns, e+d, ?_, fun v => ?_⟩
  · conv_rhs => rw [nk, mul_add]
    rw [mul_add]; omega
  obtain ⟨p', gp', hp', lp'⟩ := L v
  obtain ⟨s', gs', hs', ls'⟩ := Ls v
  refine ⟨p'*s', gr gp' gs', ?_, ?_⟩
  · have z := U.add_mem
      (hU _ (gr (sub_mem gp' hp) gs') (I.mul_mem_right _ hp'))
      (show p*(s'-s) ∈ U from hs')
    rw [sub_mul, mul_sub, sub_add_sub_cancel] at z
    exact z
  · rw [pow_add, map_mul, mul_mul_mul_comm]
    exact mul_mem lp' ls'

private lemma base (I : Ideal R) (hx : ∀ a, X a ∈ I) (n : ℕ) :
    T.Enough I n 0 := by
  intro U hU hn
  have pos (m : ℕ) (p : R) (hp : IsWeightedHomogeneous wt p m) : m ≠ 0 → p ∈ I := by
    induction hp using OAI.NumberTheory.ABC.Homogeneous.induction_on_C_add_X with
    | zero => simp
    | C => simp
    | add _ _ _ _ _ i j => exact fun h => add_mem (i h) (j h)
    | mul_X => exact fun _ => I.mul_mem_left _ (hx _)
  have zn : n = 0 := by
    by_contra h
    exact hn (fun _ hp => hU _ hp (pos _ _ hp h))
  subst n
  have g : 1 ∈ H 0 := SetLike.one_mem_graded _
  have ne : 1 ∉ U := by
    intro one
    apply hn
    intro p hp
    rw [← weightedHomogeneousComponent_eq_self hp,
      weightedHomogeneousComponent_zero (w := wt) p (fun _ => Nat.succ_ne_zero _)]
    simpa only [Algebra.smul_def, mul_one] using! U.smul_mem (p.coeff 0) one
  exact ⟨1, g, ne, 0, by simp, fun v => ⟨1, g, by simp, by simp⟩⟩

private lemma enough [Nonempty V] (B : Budget O h)
    (I : Ideal R) (hom : I.IsHomogeneous H) :
    ∃ b, ∀ n, T.Enough I n b := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    by_cases Xs : ∀ a, X a ∈ I
    · exact ⟨0, T.base I Xs⟩
    obtain ⟨a, ha⟩ := not_forall.mp Xs
    have nt : I ≠ ⊤ := fun e => ha (e.symm ▸ Submodule.mem_top)
    have recCut (m : ℕ) (p : R) (gp : p ∈ H m) (np : p ∉ I) :
        ∃ b, ∀ n, T.Enough (I ⊔ Ideal.span {p}) n b := by
      apply ih
      · refine lt_of_le_not_ge le_sup_left (fun le => ?_)
        exact np ((le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton _)))
      · refine hom.sup (Ideal.homogeneous_span _ _ ?_)
        rintro q rfl
        exact ⟨m, gp⟩
    by_cases prI : I.IsPrime
    · obtain ⟨m, e, p, pm, he, gp, np, L⟩ := T.cut B I hom prI a ha
      obtain ⟨b, hb⟩ := recCut m p gp np
      refine ⟨b, fun n => ?_⟩
      induction n using Nat.strong_induction_on with
      | h n ih =>
        exact T.step I I hom gp e L (fun _ => I.mul_mem_left p) n b b b
          (hb n) (fun k h => ih k (by omega)) le_rfl (by omega)

    rw [hom.isPrime_iff, and_iff_right nt] at prI
    push Not at prI
    obtain ⟨p, q, ⟨m, gp⟩, ⟨j, gq⟩, pq, np, nq⟩ := prI
    obtain ⟨e, c, nc, L⟩ := T.bounded B p
    obtain ⟨b, hb⟩ := recCut m (C c*p) (c_mul_hom gp c) (c_mul_notMem nc np)
    obtain ⟨d, hd⟩ := recCut j q gq nq
    refine ⟨b+d+N*e, fun n => T.step I (I ⊔ Ideal.span {q}) hom (c_mul_hom gp c)
      e ?_ ?_ n _ b d (hb n) (fun k _ => hd k) (by omega) (by omega)⟩
    · intro v
      exact ⟨_, c_mul_hom gp c, by rw [sub_self]; exact zero_mem _,
        by rw [← mul_assoc, ← map_mul]; exact (L v).2⟩
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [mul_add, mul_assoc (C c) p (q*w), ← mul_assoc p q w]
      exact add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ (I.mul_mem_right w pq))

lemma vector [Nonempty V] (B : Budget O h) (hN : 0 < N) :
    ∃ b : ℕ, ∀ (n e : ℕ), (G)*n + b ≤ N*e → ∀ U : Submodule F R, ¬ H n ≤ U →
      ∃ p ∈ H n, p ∉ U ∧
        ∀ v, ∃ q ∈ H n, q-p ∈ U ∧ C (h v ^ e) * q ∈ T.lattice v := by
  have hom : (⊥ : Ideal R).IsHomogeneous H := by
    rw [← Ideal.span_empty]
    exact Ideal.homogeneous_span _ _ (by simp)
  obtain ⟨b, hb⟩ := T.enough B ⊥ hom
  refine ⟨b, fun n e ge U hU => ?_⟩
  obtain ⟨p, gp, np, d, gd, L⟩ := hb n U (by simp +contextual) hU
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_mul_le_mul_left (gd.trans ge) hN)
  refine ⟨p, gp, np, fun v => ?_⟩
  obtain ⟨q, gq, dq, lq⟩ := L v
  refine ⟨q, gq, dq, ?_⟩
  rw [add_comm, pow_add, map_mul, mul_assoc]
  exact mul_mem (T.c_mem (pow_mem (B.integral v) _)) lq

end Test
end OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration
