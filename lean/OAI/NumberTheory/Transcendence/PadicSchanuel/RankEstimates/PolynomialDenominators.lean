module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.ExponentialBounds
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Polynomial families with bounded denominators

A rational polynomial family has a common denominator at each index and a
growth bound along the chosen scale. These conditions are stable under the
operations used to form the interpolation inputs for the encoding.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction MvPolynomial Filter

variable {I : Type} {σ κ : Type*}

structure BoundedDenominatorFamily (c : GrowthScale I) (δ : ℝ) (D : I → ℕ) (f : I → MvPolynomial σ ℚ) : Prop where
  plot : c.PolynomialBounds f δ
  clears : ∀ᶠ i in c.U, ∃ p : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) p = (D i : ℚ) • f i

namespace BoundedDenominatorFamily

variable {c : GrowthScale I} {δ : ℝ} {D E : I → ℕ} {f g : I → MvPolynomial σ ℚ}

lemma dvd (h : BoundedDenominatorFamily c δ D f) (hde : ∀ᶠ i in c.U, D i ∣ E i) : BoundedDenominatorFamily c δ E f where
  plot := h.plot
  clears := by
    filter_upwards [h.clears, hde] with i hi hd
    obtain ⟨p, hp⟩ := hi
    obtain ⟨n, hn⟩ := hd
    refine ⟨n • p, ?_⟩
    rw [map_nsmul, hp, hn, Nat.mul_comm, Nat.cast_mul, mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]

lemma pow_le {j k : ℕ} (h : BoundedDenominatorFamily c δ (D ^ j) f) (hjk : j ≤ k) :
    BoundedDenominatorFamily c δ (D ^ k) f :=
  h.dvd (.of_forall fun i => pow_dvd_pow (D i) hjk)

lemma mul (h : BoundedDenominatorFamily c δ D f) (k : BoundedDenominatorFamily c δ E g) :
    BoundedDenominatorFamily c δ (D * E) (fun i => f i * g i) where
  plot := h.plot.mul k.plot
  clears := by
    filter_upwards [h.clears, k.clears] with i hi ki
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := ki
    exact ⟨p * q, by rw [map_mul, hp, hq, Pi.mul_apply, Nat.cast_mul, smul_mul_smul_comm]⟩

lemma mul_prefix (h : BoundedDenominatorFamily c δ 1 f) (k : BoundedDenominatorFamily c δ D g) :
    BoundedDenominatorFamily c δ D (fun i => f i * g i) := by
  simpa only [one_mul] using h.mul k

lemma sub (h : BoundedDenominatorFamily c δ D f) (k : BoundedDenominatorFamily c δ D g) :
    BoundedDenominatorFamily c δ D (fun i => f i - g i) where
  plot := h.plot.sub k.plot
  clears := by
    filter_upwards [h.clears, k.clears] with i hi ki
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := ki
    exact ⟨p - q, by rw [map_sub, hp, hq, smul_sub]⟩

lemma zero : BoundedDenominatorFamily c δ D (fun _ => (0 : MvPolynomial σ ℚ)) :=
  ⟨c.polynomialBounds_zero _, .of_forall fun _ => ⟨0, by simp⟩⟩

lemma neg (h : BoundedDenominatorFamily c δ D f) : BoundedDenominatorFamily c δ D (fun i => -f i) := by
  simpa only [zero_sub] using zero.sub h

lemma one (hδ : 0 ≤ δ) : BoundedDenominatorFamily c δ 1 (fun _ => (1 : MvPolynomial σ ℚ)) :=
  ⟨c.polynomialBounds_const _ hδ, .of_forall fun _ => ⟨1, by simp⟩⟩

lemma var (hδ : 0 ≤ δ) (j : σ) : BoundedDenominatorFamily c δ 1 (fun _ => X j) :=
  ⟨c.polynomialBounds_const _ hδ, .of_forall fun _ => ⟨X j, by simp⟩⟩

lemma pow_prefix (h : BoundedDenominatorFamily c δ 1 f) (hδ : 0 ≤ δ) (n : ℕ) :
    BoundedDenominatorFamily c δ 1 (fun i => f i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact one hδ
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul_prefix h

lemma int {φ : I → MvPolynomial σ ℤ} (h : c.PolynomialBounds φ δ) :
    BoundedDenominatorFamily c δ 1 (fun i => map (Int.castRingHom ℚ) (φ i)) where
  plot := h.map _ fun _ => by simp
  clears := .of_forall fun i => ⟨φ i, by simp⟩

lemma rename (h : BoundedDenominatorFamily c δ D f) (u : σ → κ) :
    BoundedDenominatorFamily c δ D (fun i => rename u (f i)) where
  plot := h.plot.rename u
  clears := h.clears.mono fun _ ⟨p, hp⟩ =>
    ⟨MvPolynomial.rename u p, by rw [map_rename, hp, map_smul]⟩

lemma monomial (hδ : 0 ≤ δ) {x : I → κ → MvPolynomial σ ℚ}
    (hx : ∀ j, BoundedDenominatorFamily c δ D (fun i => x i j)) (m : κ →₀ ℕ) :
    BoundedDenominatorFamily c δ (D ^ m.degree) (fun i => monoEval m (x i)) := by
  induction m using Finsupp.induction_single_one with
  | zero =>
    simpa using one hδ
  | step m j ih =>
    simpa [monoEval_add, pow_succ] using ih.mul (hx j)

lemma monomial_prefix (hδ : 0 ≤ δ) {x : I → κ → MvPolynomial σ ℚ}
    (hx : ∀ j, BoundedDenominatorFamily c δ 1 (fun i => x i j)) (m : κ →₀ ℕ) :
    BoundedDenominatorFamily c δ 1 (fun i => monoEval m (x i)) := by
  simpa only [one_pow] using monomial hδ hx m

end BoundedDenominatorFamily
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
