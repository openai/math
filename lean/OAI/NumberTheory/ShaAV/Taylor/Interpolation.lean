module

public import OAI.NumberTheory.ShaAV.Taylor.Balancing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous interpolation

Specialization of dyadic balancing to homogeneous polynomial evaluation,
and a CRT lemma for imposing several evaluation targets ("marks").
These will work in Taylor rings over local good-place coefficient subrings:
the target is an arbitrary integral jet and the interpolating polynomial must
have integral coefficients.

For mixed interpolation there is one further evaluation target ("test")
over a possibly different algebra, e.g. shorter jets. We first meet this
target on its own; we can then correct the marks without disturbing the test
at a degree cost given by separation from the **test** (one separator for
each mark, not multiplied together).
-/

@[expose] public section
namespace SAV.Packet

open MvPolynomial

variable {ι R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

variable (R) in
/-- Can interpolate any value in all degrees from `k` on. -/
def Spans (v : ι → A) (k : ℕ) : Prop :=
  ∀ d, k ≤ d → ∀ x, ∃ f : MvPolynomial ι R, f.IsHomogeneous d ∧ aeval v f = x

variable (R) in
/-- A separator evaluating to a unit at `v` and to zero at `w`. -/
def Sep (v : ι → A) (w : ι → B) (k : ℕ) : Prop :=
  ∃ f : MvPolynomial ι R, f.IsHomogeneous k ∧ IsUnit (aeval v f) ∧ aeval w f = 0

section Transport

variable (R)

/-- Degree-`d` evaluation is exactly the `d`-th power of the span. -/
theorem mem_span_power (v : ι → A) (d : ℕ) (x : A) :
    x ∈ Submodule.span R (Set.range v) ^ d ↔
      ∃ f : MvPolynomial ι R, f.IsHomogeneous d ∧ aeval v f = x := by
  let E : MvPolynomial ι R →ₐ[R] A := aeval v
  have ev : E.toLinearMap ∘ X = v := funext fun i ↦ aeval_X v i
  have h₁ : Submodule.span R (Set.range v) =
      (homogeneousSubmodule ι R 1).map E.toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, ev]
  rw [h₁, ← Submodule.map_pow, homogeneousSubmodule_one_pow, Submodule.mem_map]
  rfl

variable {R}

/-- Pairwise transport implies interpolation transport with cost two. -/
theorem spans_of_transport {K : Type*} (v : K → ι → A)
    (one : ∀ a, (1 : A) ∈ Submodule.span R (Set.range (v a)))
    (pair : ∀ a c, ∃ b, Below
      (Submodule.span R (Set.range (v a)) * Submodule.span R (Set.range (v b)))
      (Submodule.span R (Set.range (v c)) ^ 2))
    (a : K) (k : ℕ) (ha : Submodule.span R (Set.range (v a)) ^ k = ⊤) (c : K) :
    Spans R (v c) (k + 2) := by
  have hc := (transport (fun t ↦ Submodule.span R (Set.range (v t))) one pair a c k).eq_top ha
  intro d hd x
  rw [← mem_span_power]
  apply (pow_le_pow_right' (Submodule.one_le.mpr (one c)) hd)
  rw [hc]
  trivial

end Transport

section CRT

variable {M : Type*} [Fintype M]
variable (v : M → ι → A) {k s : ℕ}
variable (hs : ∀ i, Spans R (v i) k)
variable (sep : Pairwise (fun i j ↦ Sep R (v i) (v j) s))
include sep

private theorem sep_prod (i : M) :
    ∃ f : MvPolynomial ι R,
      f.IsHomogeneous ((Fintype.card M - 1) * s) ∧
      IsUnit (aeval (v i) f) ∧
      ∀ j, i ≠ j → aeval (v j) f = 0 := by
  classical
  have h (j : M) : ∃ g : MvPolynomial ι R, i ≠ j →
      g.IsHomogeneous s ∧ IsUnit (aeval (v i) g) ∧ aeval (v j) g = 0 := by
    by_cases hij : i ≠ j
    · obtain ⟨g, hg⟩ := sep hij
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h ↦ (hij h).elim⟩
  choose g hg using h
  let t := Finset.univ.erase i
  have ht (j : M) (hj : j ∈ t) := hg j (Ne.symm (Finset.mem_erase.mp hj).1)
  refine ⟨∏ j ∈ t, g j, ?_, ?_, ?_⟩
  · have hdeg := IsHomogeneous.prod t g (fun _ ↦ s) fun j hj ↦ (ht j hj).1
    simpa [t] using hdeg
  · rw [map_prod, IsUnit.prod_iff]
    exact fun j hj ↦ (ht j hj).2.1
  · intro j hij
    rw [map_prod]
    have hj : j ∈ t := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    exact Finset.prod_eq_zero hj (ht j hj).2.2

include hs

private theorem interpolate_ideal
    (J : Ideal (MvPolynomial ι R)) (t : ℕ)
    (hJ : ∀ i, ∃ g ∈ J, g.IsHomogeneous t ∧ IsUnit (aeval (v i) g))
    {d : ℕ} (hd : k + (Fintype.card M - 1) * s + t ≤ d)
    (x : M → A) :
    ∃ f ∈ J, f.IsHomogeneous d ∧ ∀ i, aeval (v i) f = x i := by
  have h (i : M) : ∃ f ∈ J,
      f.IsHomogeneous d ∧ aeval (v i) f = x i ∧ ∀ j, i ≠ j → aeval (v j) f = 0 := by
    let m := (Fintype.card M - 1) * s
    obtain ⟨g, hg, dg, ug⟩ := hJ i
    obtain ⟨p, dp, up, vanish⟩ := sep_prod v sep i
    obtain ⟨a, ha⟩ := (up.mul ug).exists_left_inv
    obtain ⟨q, dq, hq⟩ := hs i (d - (m + t)) (by dsimp [m]; omega) (x i * a)
    refine ⟨q * (p * g), J.mul_mem_left _ (J.mul_mem_left _ hg), ?_, ?_, ?_⟩
    · have dh : (q * (p * g)).IsHomogeneous (d - (m + t) + (m + t)) := dq.mul (dp.mul dg)
      rwa [Nat.sub_add_cancel (by dsimp [m]; omega)] at dh
    · rw [map_mul, map_mul, hq, mul_assoc, ha, mul_one]
    · intro j hij
      rw [map_mul, map_mul, vanish j hij, zero_mul, mul_zero]
  choose f hf df eqv vanish using h
  refine ⟨∑ i, f i, J.sum_mem (fun i _ ↦ hf i), .sum _ _ _ (fun i _ ↦ df i), ?_⟩
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · exact eqv i
  · exact fun j _ hji ↦ vanish j i hji
  · simp

/-- Simultaneous interpolation at marks via pairwise separators. -/
theorem interpolate {d : ℕ} (hd : k + (Fintype.card M - 1) * s ≤ d)
    (x : M → A) :
    ∃ f : MvPolynomial ι R, f.IsHomogeneous d ∧ ∀ i, aeval (v i) f = x i := by
  have h := interpolate_ideal v hs sep ⊤ 0
    (fun _ ↦ ⟨1, trivial, isHomogeneous_one _ _, by rw [map_one]; exact isUnit_one⟩)
    (by simpa using hd) x
  obtain ⟨f, _, hf⟩ := h
  exact ⟨f, hf⟩

/-- Additionally realize a test value, paying one separator vanishing there. -/
theorem interpolate_test (w : ι → B) {t d : ℕ}
    (sepw : ∀ i, Sep R (v i) w t)
    (hd : k + (Fintype.card M - 1) * s + t ≤ d)
    (x : M → A) (y : B)
    (hy : ∃ g : MvPolynomial ι R, g.IsHomogeneous d ∧ aeval w g = y) :
    ∃ f : MvPolynomial ι R,
      f.IsHomogeneous d ∧ (∀ i, aeval (v i) f = x i) ∧ aeval w f = y := by
  obtain ⟨g, dg, hg⟩ := hy
  let J : Ideal (MvPolynomial ι R) := RingHom.ker (aeval w)
  have hJ (i : M) : ∃ p ∈ J, p.IsHomogeneous t ∧ IsUnit (aeval (v i) p) := by
    obtain ⟨p, dp, up, hp⟩ := sepw i
    exact ⟨p, RingHom.mem_ker.mpr hp, dp, up⟩
  obtain ⟨q, hq, dq, eqv⟩ := interpolate_ideal v hs sep J t hJ hd
    (fun i ↦ x i - aeval (v i) g)
  refine ⟨q + g, dq.add dg, ?_, ?_⟩
  · intro i
    rw [map_add, eqv, sub_add_cancel]
  · have hq' : aeval w q = 0 := RingHom.mem_ker.mp hq
    rw [map_add, hq', hg, zero_add]

end CRT

end SAV.Packet
