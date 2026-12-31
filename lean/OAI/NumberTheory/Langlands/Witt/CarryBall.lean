module

public import OAI.NumberTheory.Langlands.TeichMul
public import OAI.NumberTheory.Langlands.BallMap

/-!
# The Witt vectors in a ball form an additive subgroup

Proof trick: rescale by the Teichmüller lift of a polynomial variable.
A Witt vector has all digits of norm ≤ c iff the rescaled vector has
all coefficients in the subring of polynomials whose coefficient of
degree i has norm ≤ c^i.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt

open Langlands

open Polynomial IsUltrametricDist

variable (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]

private def ballPoly {c : ℝ} (hc : 0 ≤ c) : Subring R[X] where
  carrier := {f | ∀ i, ‖f.coeff i‖ ≤ c^i}
  zero_mem' i := by simp; positivity
  one_mem' i := by
    rw [coeff_one]
    split
    · subst i; simp
    · rw [norm_zero]; positivity
  add_mem' hf hg i := by
    rw [coeff_add]
    exact (norm_add_le_max _ _).trans (max_le (hf i) (hg i))
  neg_mem' hf i := by rw [coeff_neg, norm_neg]; exact hf i
  mul_mem' hf hg i := by
    rw [coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    rintro ⟨j,k⟩ hjk
    have : j+k = i := Finset.mem_antidiagonal.mp hjk
    rw [← this, pow_add]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (hf j) (hg k) (norm_nonneg _) (by positivity))

variable {R} {c : ℝ}
variable {p : ℕ} [Fact p.Prime]

local notation "W" => WittVector p

private lemma coeff_range_iff {A : Type*} [CommRing A] (S : Subring A) (x : W A) :
    x ∈ (WittVector.map S.subtype).range ↔ ∀ i, x.coeff i ∈ S := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [WittVector.map_coeff]
    exact (y.coeff i).2
  · intro h
    exact ⟨WittVector.mk p (fun i => ⟨x.coeff i, h i⟩),
      WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl⟩

private def subgroup (hc : 0 ≤ c) : AddSubgroup (W R) :=
  (WittVector.map (ballPoly R hc).subtype).range.toAddSubgroup.comap
    ((AddMonoidHom.mulLeft (WittVector.teichmuller p X)).comp (WittVector.map C).toAddMonoidHom)

variable [NormPowClass R] [PerfectRing R p]

private lemma mem_subgroup (hc : 0 ≤ c) (x : W R) :
    x ∈ subgroup hc ↔ ∀ i, ‖x.digit i‖ ≤ c := by
  change WittVector.teichmuller p X * WittVector.map C x ∈
    (WittVector.map (ballPoly R hc).subtype).range ↔ _
  rw [coeff_range_iff]
  refine forall_congr' fun i => ?_
  rw [WittVector.coeff_teichmuller_mul, WittVector.map_coeff,
    ← pow_le_pow_iff_left₀ (norm_nonneg _) hc (pow_ne_zero i (Fact.out : p.Prime).ne_zero),
    ← norm_pow_eq, WittVector.digit_pow, mul_comm]
  constructor
  · intro h
    simpa using h (p^i)
  · intro h j
    rw [coeff_C_mul_X_pow]
    split
    · subst j; exact h
    · rw [norm_zero]; positivity

variable {x y : WittVector p R}

public lemma ball_add (hx : ∀ i, ‖x.digit i‖ ≤ c) (hy : ∀ i, ‖y.digit i‖ ≤ c) :
    ∀ i, ‖(x+y).digit i‖ ≤ c := by
  have hc := (norm_nonneg _).trans (hx 0)
  exact (mem_subgroup hc (x+y)).mp ((subgroup (p := p) (R := R) hc).add_mem
    ((mem_subgroup hc x).mpr hx) ((mem_subgroup hc y).mpr hy))

public lemma ball_neg (hx : ∀ i, ‖x.digit i‖ ≤ c) :
    ∀ i, ‖(-x).digit i‖ ≤ c := by
  have hc := (norm_nonneg _).trans (hx 0)
  exact (mem_subgroup hc (-x)).mp ((subgroup (p := p) (R := R) hc).neg_mem
    ((mem_subgroup hc x).mpr hx))

end OAI.NumberTheory.Langlands.Witt
