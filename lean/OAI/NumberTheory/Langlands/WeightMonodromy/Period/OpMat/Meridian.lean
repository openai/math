module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat.Pane
public import OAI.NumberTheory.Langlands.PassiveGraph

/-!
# Recovering one prefix in the power test

This is matrix algebra on the final-stage tagged columns. The early formula
has a power indexed `k` and common suffix mask `u`. The late formula has
a linear combination of powers and late suffix mask `v`. Combining them
clears the early suffix, yielding columns supported in a prefix pane.

A linear independence hypothesis (distinguished early power `k₀` not in
the span of the others used) and nondegeneracy on the corresponding
coefficient of the linear combination allow one to prove one such column
carries a whole prefix. Key: right operations on displayed matrices are
done using left multiplication on entries, hence pass freely over digit
operations on the right.

General statement here: `carries_meridian`. The meridian is a choice of
tag coefficients, with a formula usable even statically (by stamps).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat

open PageMatrix

variable {R : Type*} [Ring R]

section

variable {B : Type*} [Fintype B]

/-- A column lands in `e`, and gives split injection of one digit-part `r`. -/
structure Carries (x : Matrix B Unit R) (e : Matrix B B R) (r : R) : Prop where
  lands : e * x = x
  supported : x * knob r = x
  split : ∃ t : Matrix Unit B R, t * x = knob r

variable {I S : Type*} [Fintype I] [DecidableEq I] [MetricSpace S] [Zero S]
  {x : Matrix B Unit R} {e : Matrix B B R} {r : R}

/-- If a column carries a digit-part, then it hits some sub-idempotent
of that rank. -/
theorem Carries.shard (h : Carries x e r) (he : IsIdempotentElem e)
    (P : SplitBook (Matrix I I R) S) (a : B ↪ I) (i : I) :
    ∃ z : Matrix B B R, SubIdem z e ∧ Hits x z ∧
      P.rk (box a z) = P.rk (Matrix.single i i r) := by
  obtain ⟨t, ht⟩ := h.split
  have tz : t * e * x = knob r := by rw [Matrix.mul_assoc, h.lands, ht]
  have hits : Hits x (x * (t * e)) := ⟨by rw [Matrix.mul_assoc, tz, h.supported], _, rfl⟩
  refine ⟨_, ⟨hits.idem, he, ?_, ?_⟩, hits, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc t, he.eq]
  · rw [← Matrix.mul_assoc, h.lands]
  · let X := inc (R := R) a * x
    let Y := t * e * prj (R := R) a
    have hYX : Y * X = knob r := by
      dsimp only [X, Y]
      rw [Matrix.mul_assoc, prj_inc_assoc, tz]
    have hXY : X * Y = box a (x * (t * e)) := by simp only [X, Y, box_eq, Matrix.mul_assoc]
    have hXYX : X * Y * X = X := by
      rw [Matrix.mul_assoc, hYX]
      dsimp only [X]
      rw [Matrix.mul_assoc, h.supported]
    rw [← hXY, P.rk_box_shift (cell i) hXYX, hYX, box_eq', paste_cell, knob_apply]

end

open Matrix

variable {A : Type*} [CommRing A] {d m : ℕ} (f : A →+* R)

local notation "Mat" => BoxMat d A
local notation "Tags" => Fin (m+1)

section
variable (Q : Fin m → BoxMat d A) (c : Fin m → A) (M : BoxMat d A)
  (u v g : R)

/-- Tag coefficients choice: late column gets section `g`, and the early
columns subtract off the suffix component. -/
def meridian (b : Fin m → R) (v g : R) : Matrix Tags Unit R :=
  inc (R := R) (cell (Fin.last m)) * knob g -
  ∑ k : Fin m, inc (R := R) (cell k.castSucc) * knob (b k * v * g)

private def pulse (q : Mat) (M : Mat) : Matrix (Axis d) Unit R :=
  flat (f.mapMatrix (q * M))

private theorem pulse_sum :
    pulse f (∑ k, c k • Q k) M = ∑ k, pulse f (Q k) M * knob (f (c k)) := by
  simp only [pulse, Matrix.sum_mul, map_sum, flat_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (c k • Q k) * M = Q k * M * sc (Fin d) (c k) := by
    rw [Matrix.smul_mul]
    ext
    simp [mul_comm]
  have he : f.mapMatrix (sc (Fin d) (c k)) = sc (Fin d) (f (c k)) := sc_map f _
  rw [h, map_mul, he, flat_mul_sc]

/-- Combining per the meridian choice leaves a sum over `k` of columns
supported on prefix. -/
private theorem meridian_eq (X : Matrix (Axis d) Tags R)
    (early : ∀ k : Fin m, X * inc (R := R) (cell k.castSucc) =
      pulse f (Q k) M * knob u)
    (late : X * inc (R := R) (cell (Fin.last m)) =
      pulse f (∑ k, c k • Q k) M * knob v) :
    X * meridian (f ∘ c) v g =
    ∑ k, pulse f (Q k) M * knob ((1-u) * (f (c k) * v * g)) := by
  rw [meridian, Matrix.mul_sub, ← Matrix.mul_assoc, late, pulse_sum, Matrix.sum_mul,
    Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_assoc X, early, _root_.sub_mul (1:R), one_mul, map_sub, Matrix.mul_sub]
  simp only [Function.comp_apply, Matrix.mul_assoc, map_mul]

end

/-- A row testing `vec q` before the common `M` can be implemented on
the output, by undoing that factor on columns. We don't require that either
the factor or its inverse commutes with digit operations. -/
private theorem pulse_test (M : Mat) (hM : IsUnit (f.mapMatrix M)ᵀ) (row : Axis d → A) :
    ∃ t : Matrix Unit (Axis d) R, ∀ q : Mat,
      t * pulse f q M = knob (f (row ⬝ᵥ q.vec)) := by
  let row' := covec (f ∘ row)
  have hunit := hM.map onCol
  obtain ⟨y, hy⟩ := hunit.exists_left_inv
  refine ⟨row' * y, fun q => ?_⟩
  have p : pulse f q M = onCol (f.mapMatrix M)ᵀ * flat (f.mapMatrix q) := by
    rw [pulse, map_mul]
    exact flat_mul_map ..
  have hrow : (f ∘ row) ⬝ᵥ (f.mapMatrix q).vec = f (row ⬝ᵥ q.vec) := by
    simp only [dotProduct, map_sum, map_mul]; rfl
  dsimp only [row']
  rw [p, Matrix.mul_assoc, ← Matrix.mul_assoc y, hy, Matrix.one_mul, covec_flat, hrow]

/-- The meridian column carries a prefix.

* `A` coefficient ring (series with markers), `P` implicitly the co
  projection onto rows `s`. `Q` early powers landing in `P`.
* `X` output matrix on tags. Early column `k` has `Q k` and suffix mask
  `u`; late column has power combination `c` and late mask `v`.
  All share a factor `M` on the right in displayed coefficients.
* `a` distinguished index. `row` test picks it (up to unit-scale), ignoring
  terms with coefficient zero. `g` section through `c a` then prefix. -/
theorem carries_meridian {Q : Fin m → Mat} {c : Fin m → A} {M : Mat}
    {u v g : R} {s : Finset (Fin d)} {X : Matrix (Axis d) Tags R}
    {row : Axis d → A} {a : Fin m}
    (early : ∀ k : Fin m, X * inc (R := R) (cell k.castSucc) =
      flat (f.mapMatrix (Q k * M)) * knob u)
    (late : X * inc (R := R) (cell (Fin.last m)) =
      flat (f.mapMatrix ((∑ k, c k • Q k) * M)) * knob v)
    (hp : ∀ x, u * f x * u = u * f x)
    (landing : ∀ k, proj s * Q k = Q k)
    (hM : IsUnit (f.mapMatrix M)ᵀ)
    (support : g * (1-u) = g) (split : (1-u) * (f (c a) * v * g) = 1-u)
    (pick : IsUnit (f (row ⬝ᵥ (Q a).vec)))
    (zero : ∀ k, k ≠ a → row ⬝ᵥ (Q k).vec = 0 ∨ c k = 0) :
    Carries (X * meridian (f ∘ c) v g) (pane s (1-u)) (1-u) := by
  rw [meridian_eq f Q c M u v g X early late]
  constructor
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, pulse, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      prefix_pane_flat f hp, ← Matrix.mul_assoc (proj s), landing, Matrix.mul_assoc]
  · rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc, ← map_mul, _root_.mul_assoc, _root_.mul_assoc, support]
  · obtain ⟨t, ht⟩ := pulse_test f M hM row
    obtain ⟨b, hb⟩ := pick.exists_left_inv
    refine ⟨knob b * t, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Matrix.mul_assoc t, ht, split, ← Matrix.mul_assoc, ← map_mul, hb, map_one,
        Matrix.one_mul]
    · intro k _ hk
      rw [← Matrix.mul_assoc, ht]
      rcases zero k hk with h | h
      · rw [h, map_zero, map_zero, Matrix.zero_mul]
      · rw [h, map_zero, zero_mul, zero_mul, mul_zero, map_zero, Matrix.mul_zero]

/-- All tag coefficients used lie in a subring, if inputs do. -/
theorem meridian_mem (T : Subring R) {b : Fin m → R} {v g : R}
    (hb : ∀ k, b k ∈ T) (hv : v ∈ T) (hg : g ∈ T)
    (i j) :
    meridian b v g i j ∈ T := by
  have haux (k : Tags) (x : R) (hx : x ∈ T) :
      (inc (R := R) (cell k) * knob x) i j ∈ T := by
    rw [mul_sc_apply, inc, Matrix.submatrix_apply, Matrix.one_apply]
    split
    · rwa [one_mul]
    · rw [zero_mul]; exact T.zero_mem
  rw [meridian, Matrix.sub_apply, Matrix.sum_apply]
  exact T.sub_mem (haux _ _ hg) (T.sum_mem fun k _ =>
    haux _ _ (T.mul_mem (T.mul_mem (hb k) hv) hg))

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat
