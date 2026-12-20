module

public import OAI.RingTheory.PowerSeries.Substitution

/-!
# Polynomial power series

The image of the polynomial ring consists of the series whose coefficients eventually
vanish. We characterize this subring by its generators and bound degrees under products and
substitution. Substituting a positive power of the variable reflects
polynomiality.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.PowerSeries

open _root_.PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### Polynomial series -/

/-- The image of the polynomial ring in the power series ring. -/
def polynomialSubring : Subring (PowerSeries R) :=
  Polynomial.coeToPowerSeries.ringHom.range

/-- A series represented by a polynomial, equivalently a series of finite support. -/
def IsPolynomial (f : PowerSeries R) : Prop := ∃ p : Polynomial R, (p : PowerSeries R) = f

theorem mem_polynomialSubring {f : PowerSeries R} : f ∈ polynomialSubring ↔ IsPolynomial f := .rfl

theorem isPolynomial_iff {f : PowerSeries R} :
    IsPolynomial f ↔ ∃ p : Polynomial R, (p : PowerSeries R) = f := .rfl

theorem isPolynomial_coe (p : Polynomial R) : IsPolynomial (p : PowerSeries R) := ⟨p, rfl⟩

theorem isPolynomial_C (a : R) : IsPolynomial (C a) := ⟨_, Polynomial.coe_C _⟩

theorem isPolynomial_X : IsPolynomial (X : PowerSeries R) := ⟨_, Polynomial.coe_X⟩

theorem IsPolynomial.add {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f + g) :=
  polynomialSubring.add_mem hf hg

theorem IsPolynomial.mul {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f * g) :=
  polynomialSubring.mul_mem hf hg

theorem IsPolynomial.sub {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f - g) :=
  polynomialSubring.sub_mem hf hg

theorem IsPolynomial.neg {f : PowerSeries R} (hf : IsPolynomial f) :
    IsPolynomial (-f) :=
  polynomialSubring.neg_mem hf

theorem IsPolynomial.pow {f : PowerSeries R} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (f ^ n) :=
  polynomialSubring.pow_mem hf n

theorem IsPolynomial.zero : IsPolynomial (0 : PowerSeries R) :=
  polynomialSubring.zero_mem

theorem IsPolynomial.one : IsPolynomial (1 : PowerSeries R) :=
  polynomialSubring.one_mem

theorem isPolynomial_iff_coeff {f : PowerSeries R} :
    IsPolynomial f ↔ ∃ n : ℕ, ∀ m ≥ n, coeff m f = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.natDegree + 1, fun _ h =>
      (Polynomial.coeff_coe ..).trans (Polynomial.coeff_eq_zero_of_natDegree_lt h)⟩
  · rintro ⟨n, h⟩
    refine ⟨trunc n f, ext fun m => ?_⟩
    rw [Polynomial.coeff_coe, coeff_trunc]
    exact ite_eq_left_iff.mpr (fun hm => (h m (le_of_not_gt hm)).symm)

theorem isPolynomial_iff_eventually {f : PowerSeries R} :
    IsPolynomial f ↔ ∀ᶠ n in Filter.atTop, coeff n f = 0 :=
  isPolynomial_iff_coeff.trans Filter.eventually_atTop.symm

theorem polynomialSubring_le {A : Subring (PowerSeries R)}
    (hC : ∀ a, C a ∈ A) (hX : X ∈ A) : polynomialSubring ≤ A := by
  intro f hf
  obtain ⟨p, rfl⟩ := mem_polynomialSubring.mp hf
  clear hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact A.mul_mem (hC _) (A.pow_mem hX _)

theorem IsPolynomial.apply {f : PowerSeries R} (hf : IsPolynomial f)
    (φ : PowerSeries R →+* PowerSeries S) (hC : ∀ a, IsPolynomial (φ (C a)))
    (hX : IsPolynomial (φ X)) :
    IsPolynomial (φ f) :=
  polynomialSubring_le (A := polynomialSubring.comap φ) hC hX hf

theorem IsPolynomial.map {f : PowerSeries R} (hf : IsPolynomial f) (φ : R →+* S) :
    IsPolynomial (map φ f) :=
  hf.apply _ (by simpa only [map_C] using (fun a => isPolynomial_C (φ a)))
    (by rw [map_X]; exact isPolynomial_X)

theorem isPolynomial_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (f) :
    IsPolynomial (map φ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, coeff_map, map_eq_zero_iff _ hφ]

theorem IsPolynomial.reparam {f x : PowerSeries R} (hf : IsPolynomial f)
    (hx : constantCoeff x = 0) (hp : IsPolynomial x) : IsPolynomial (reparam x f) :=
  hf.apply _ (by simp [isPolynomial_C]) (by rwa [reparam_X hx])

theorem IsPolynomial.translate {f : PowerSeries R} (hf : IsPolynomial f) :
    IsPolynomial (translate f) :=
  hf.apply _ (by simp [isPolynomial_C])
    (by rw [translate_X]; exact isPolynomial_X.add (isPolynomial_C _))

theorem isPolynomial_reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) :
    IsPolynomial (reparam (X ^ q) f) ↔ IsPolynomial f := by
  constructor
  · rw [isPolynomial_iff_coeff, isPolynomial_iff_coeff, reparam_X_pow hq]
    rintro ⟨n, h⟩
    refine ⟨n, fun m hm => ?_⟩
    rw [← coeff_expand_mul q hq]
    exact h _ (hm.trans (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hq)))
  · intro h
    exact h.reparam (by simp [hq]) (isPolynomial_X.pow q)

/-! ### Polynomial degree bounds -/

/-- All coefficients above degree `d` vanish. -/
def HasDegreeLE (f : R⟦X⟧) (d : ℕ) : Prop :=
  ∀ i : ℕ, d < i → coeff i f = 0

variable {f g : R⟦X⟧} {d e : ℕ}

theorem hasDegreeLE_coe {p : Polynomial R} : HasDegreeLE (p : R⟦X⟧) d ↔ p.natDegree ≤ d := by
  simp only [HasDegreeLE, Polynomial.coeff_coe, Polynomial.natDegree_le_iff_coeff_eq_zero]

namespace HasDegreeLE

theorem isPolynomial (h : HasDegreeLE f d) : IsPolynomial f :=
  isPolynomial_iff_coeff.mpr ⟨d + 1, h⟩

theorem exists_polynomial (h : HasDegreeLE f d) : ∃ p : Polynomial R, p.natDegree ≤ d ∧ ↑p = f := by
  obtain ⟨p, rfl⟩ := h.isPolynomial
  exact ⟨p, hasDegreeLE_coe.mp h, rfl⟩

theorem mono (h : HasDegreeLE f d) (hle : d ≤ e) : HasDegreeLE f e :=
  fun i hi => h i (lt_of_le_of_lt hle hi)

theorem zero : HasDegreeLE (0 : R⟦X⟧) d :=
  fun _ _ => map_zero _

theorem add (hf : HasDegreeLE f d) (hg : HasDegreeLE g d) : HasDegreeLE (f + g) d :=
  fun i h => by rw [map_add, hf i h, hg i h, add_zero]

theorem sub (hf : HasDegreeLE f d) (hg : HasDegreeLE g d) : HasDegreeLE (f - g) d :=
  fun i h => by rw [map_sub, hf i h, hg i h, sub_zero]

theorem sum {ι : Type*} {s : Finset ι} {v : ι → R⟦X⟧}
    (h : ∀ i ∈ s, HasDegreeLE (v i) d) : HasDegreeLE (∑ i ∈ s, v i) d :=
  fun _ hi => by rw [map_sum]; exact Finset.sum_eq_zero fun i hi' => h i hi' _ hi

theorem one : HasDegreeLE (1 : R⟦X⟧) d :=
  fun _ h => by rw [coeff_one, ite_eq_right (by omega)]

theorem mul (hf : HasDegreeLE f d) (hg : HasDegreeLE g e) : HasDegreeLE (f * g) (d + e) := by
  obtain ⟨a, ha, rfl⟩ := hf.exists_polynomial
  obtain ⟨b, hb, rfl⟩ := hg.exists_polynomial
  rw [← Polynomial.coe_mul, hasDegreeLE_coe]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)

theorem pow (hf : HasDegreeLE f d) (n : ℕ) : HasDegreeLE (f ^ n) (d * n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact ih.mul hf

theorem map (hf : HasDegreeLE f d) (φ : R →+* S) : HasDegreeLE (map φ f) d :=
  fun i h => by rw [coeff_map, hf i h, map_zero]

theorem reparam (hf : HasDegreeLE f d) (h₀ : constantCoeff g = 0) (hg : HasDegreeLE g e) :
    HasDegreeLE (reparam g f) (d * e) := by
  intro i hi
  rw [coeff_reparam h₀]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt j d with h | h
  · rw [hg.pow j i, mul_zero]
    rw [Nat.mul_comm e j]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hi
  · rw [hf j h, zero_mul]

theorem C (a : R) : HasDegreeLE (C a) d :=
  fun i h => by rw [coeff_C, ite_eq_right (by omega)]

theorem X : HasDegreeLE (X : R⟦X⟧) 1 :=
  fun i h => by rw [coeff_X, ite_eq_right (by omega)]

end HasDegreeLE

theorem IsPolynomial.exists_hasDegreeLE (hf : IsPolynomial f) : ∃ d, HasDegreeLE f d := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨_, hasDegreeLE_coe.mpr le_rfl⟩

theorem exists_hasDegreeLE {ι : Type*} [Finite ι] {v : ι → R⟦X⟧} (h : ∀ i, IsPolynomial (v i)) :
    ∃ d, ∀ i, HasDegreeLE (v i) d := by
  cases nonempty_fintype ι
  choose d hd using fun i => (h i).exists_hasDegreeLE
  exact ⟨Finset.univ.sup d, fun i => (hd i).mono (Finset.le_sup (Finset.mem_univ i))⟩

end OAI.RingTheory.PowerSeries
