module

public import OAI.ArithmeticGeometry.Langlands.Depth
public import OAI.NumberTheory.Langlands.BallMap
public import OAI.NumberTheory.Langlands.WittFrobenius

import OAI.NumberTheory.Langlands.Witt.Laurent.Carry

/-!
# Bracket ideals

On integral and rational Witt vectors of the unit ball, the bracket
ideal imposes a depth bound on every Teichmüller digit.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]
variable {s t : ℝ}

namespace Laurent

variable (p R) in
/-- Ideal of elements whose digits all have depth at least s. -/
public def bracket (s : ℝ) : Ideal (Laurent p (unitBall R)) where
  carrier := {x | ∀ i, Deep p (x.digit i) s}
  zero_mem' i := by simp [Deep, pRad_nonneg]
  add_mem' hx hy := digit_add_le hx hy
  smul_mem' x y hy i := by
    change ‖(x*y).digit i‖ ≤ _
    simpa only [one_mul] using digit_mul_le (fun i => unitBall.norm_le_one (x.digit i)) hy i

public section

variable {x y : Laurent p (unitBall R)}

lemma mem_bracket : x ∈ bracket p R s ↔ ∀ i, Deep p (x.digit i) s := Iff.rfl

lemma bracket_anti (h : s ≤ t) : bracket p R t ≤ bracket p R s := by
  intro x hx
  rw [mem_bracket] at *
  exact fun i => (hx i).mono h

lemma mul_mem_bracket (hx : x ∈ bracket p R s) (hy : y ∈ bracket p R t) :
    x * y ∈ bracket p R (s+t) := by
  rw [mem_bracket] at *
  intro i
  rw [Deep, pRad_add]
  exact digit_mul_le hx hy i


lemma bracket_sep (hx : ∀ s, x ∈ bracket p R s) : x = 0 := by
  refine ext_digit fun i => ?_
  rw [digit_zero]
  exact eq_zero_of_forall_deep (p := p) fun s => mem_bracket.mp (hx s) i

lemma frob_mem_bracket :
    frob x ∈ bracket p R (p*s) ↔ x ∈ bracket p R s := by
  rw [mem_bracket, mem_bracket]
  refine forall_congr' fun i => ?_
  have e : pRad p (p*s) = pRad p s ^ p := by
    unfold pRad
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), neg_mul, mul_comm]
  rw [Deep, Deep, digit_frob, norm_pow_eq, e]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (pRad_nonneg _ _) (Fact.out : p.Prime).ne_zero

lemma teich_mem_bracket {a : unitBall R} :
    teich p a ∈ bracket p R s ↔ Deep p a s := by
  rw [mem_bracket]
  constructor
  · intro h; simpa using h 0
  · intro h i
    rw [digit_teich]
    split
    · exact h
    · simp [Deep, pRad_nonneg]

end
end Laurent

@[expose] public section

variable (p R) in
/-- Ideal of elements whose digits all have depth at least s. -/
def bracket (s : ℝ) : Ideal (WittVector p (unitBall R)) :=
  (Laurent.bracket p R s).comap Laurent.of

variable {x y : WittVector p (unitBall R)}

@[simp] lemma of_mem_bracket :
    Laurent.of x ∈ Laurent.bracket p R s ↔ x ∈ bracket p R s := Iff.rfl

lemma mem_bracket :
    x ∈ bracket p R s ↔ ∀ i, Deep p (x.digit i) s := by
  rw [← of_mem_bracket, Laurent.mem_bracket]
  constructor
  · intro h i; simpa using h i
  · intro h i
    cases i with
    | ofNat i => simpa using h i
    | negSucc i =>
      rw [Laurent.digit_of_neg _ (by omega)]
      simp [Deep, pRad_nonneg]

lemma teichmuller_mem_bracket {a : unitBall R} :
    WittVector.teichmuller p a ∈ bracket p R s ↔ Deep p a s :=
  Laurent.teich_mem_bracket

lemma bracket_anti (h : s ≤ t) : bracket p R t ≤ bracket p R s :=
  Ideal.comap_mono (Laurent.bracket_anti h)

lemma mul_mem_bracket (hx : x ∈ bracket p R s) (hy : y ∈ bracket p R t) :
    x * y ∈ bracket p R (s+t) := by
  rw [← of_mem_bracket, map_mul]
  exact Laurent.mul_mem_bracket hx hy

lemma bracket_sep (hx : ∀ s, x ∈ bracket p R s) : x = 0 :=
  Laurent.of_injective (by rw [map_zero]; exact Laurent.bracket_sep hx)

lemma frob_mem_bracket :
    frob x ∈ bracket p R (p*s) ↔ x ∈ bracket p R s := by
  rw [← of_mem_bracket, ← laurent_frob_of, Laurent.frob_mem_bracket, of_mem_bracket]

lemma p_mul_mem_bracket :
    (p : WittVector p (unitBall R)) * x ∈ bracket p R s ↔ x ∈ bracket p R s := by
  rw [← of_mem_bracket, ← of_mem_bracket (x := x), map_mul, map_natCast]
  exact Ideal.unit_mul_mem_iff_mem _ Laurent.isUnit_p

end
end OAI.NumberTheory.Langlands.Witt
