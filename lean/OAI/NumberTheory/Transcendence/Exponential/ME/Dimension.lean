module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Test
import OAI.NumberTheory.Transcendence.Exponential.ME.Hermite
import Mathlib.LinearAlgebra.Lagrange

/-! # Compression of the automorphic test space

Let R be the rank of the formal coefficient vectors of the tests; equivalently
the rank at a *single* nonzero frame, by independence. Let H be the automorphic
space they generate, allowing *all* frames. We bound dim H in terms of R.

At first sight interpolation in the two frame variables of degree <8d
would suggest O(d² R). The gain here is a factor depth Y:

* Restrict the coefficient vectors to columns in a block of Y frequencies.
* This projected span (dim ≤ R) is stable under multiplying coefficients
  by arbitrary frequency-dependent scalars. Indeed, the exponential-polynomial
  jet tests (first YL derivative tests) span, after projection on this block,
  all combinations coming from arbitrary jet data by Hermite interpolation.
* So in this block one need only sample frames up to scalar, at 8d+1 points
  on the projective line, by homogeneity.
* Taking all d/Y blocks gives dim H ≤ (d/Y)(8d+1) R.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

open Module

variable {p : Param} (P : p.ArrayCoeff)

/-- Formal span of the tests. -/
def testSpace : Submodule ℂ (Coeff p.k p.d) :=
  Submodule.span ℂ (Set.range (fun r : Fin p.tests => testVec P r))

/-- Rank of the tests. -/
def testRank := finrank ℂ (testSpace P)

/-- Full automorphic span. -/
def testHull : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : Frame × Fin p.tests => testFn P i.2 i.1))

lemma test_mem (r : Fin p.tests) : testVec P r ∈ testSpace P :=
  Submodule.subset_span ⟨r, rfl⟩

lemma testRank_le : testRank P ≤ p.tests :=
  (finrank_range_le_card (fun r : Fin p.tests => testVec P r)).trans (by simp)

lemma columns_mem (v : Frame) {a : Coeff p.k p.d} (ha : a ∈ testSpace P) :
    columns v a ∈ testHull P := by
  have h : testSpace P ≤ (testHull P).comap (columns v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨(v, r), rfl⟩
  exact h ha

lemma log_testHull (f : ℍ → ℂ) (hf : f ∈ testHull P) : LogQ 0 f := by
  change Vanish none 0 f
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨⟨v, r⟩, rfl⟩ := h; exact log_columns v _
  | zero => exact .zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul _ _ _ hx => exact hx.smul _

lemma slash_testHull (f : ℍ → ℂ) (hf : f ∈ testHull P) (γ : SL(2, ℤ)) :
    f ∣[(12 * p.k : ℤ)] γ ∈ testHull P := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨v, r⟩, rfl⟩ := h
    change (testFn P r v) ∣[_] _ ∈ _
    rw [testFn, slash_columns]
    exact columns_mem P _ (test_mem P r)
  | zero => rw [SlashAction.zero_slash]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [SlashAction.add_slash]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [SL_smul_slash]; exact Submodule.smul_mem _ _ hx

/-- Number of blocks. -/
def blocks (p : Param) := p.1 ^ 13

private def splitBlocks (p : Param) : Fin p.d ≃ Fin (blocks p) × Fin p.depth :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact pow_add p.1 13 40)

private def block (j : Fin p.d) := (splitBlocks p j).1

private lemma realize (b : Fin (blocks p)) (data : Fin p.d → Fin p.L → ℂ) :
    ∃ a ∈ testSpace P, ∀ c : Col p.k p.d, block c.1 = b →
      a c = ∑ i, (P (c, i) : ℂ) * data c.1 i := by
  let e (j : Fin p.depth) := (splitBlocks p).symm (b, j)
  let x (j : Fin p.depth) : ℂ := frequency (e j)
  have hinj : Function.Injective x := by
    intro i j hij
    have he := frequency_injective (Nat.cast_injective hij)
    exact congrArg Prod.snd ((splitBlocks p).symm.injective he)
  obtain ⟨u, hu⟩ := (Hermite.jets_bijective hinj (m := fun _ => p.L) (N := p.tests)
    (by simp [Param.tests])).surjective (fun j => data (e j))
  refine ⟨∑ r : Fin p.tests, u r • testVec P r,
    Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (test_mem P r)), ?_⟩
  intro c hc
  obtain ⟨j, hj⟩ : ∃ j, e j = c.1 := by
    refine ⟨(splitBlocks p c.1).2, (splitBlocks p).symm_apply_eq.mpr ?_⟩
    exact Prod.ext hc.symm rfl

  have hd (i : Fin p.L) :
      data c.1 i = ∑ r : Fin p.tests, u r * (jet r (frequency c.1) i : ℂ) := by
    rw [← hj]
    unfold jet
    push_cast
    exact (congrFun (congrFun hu j) i).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, testVec, ArrayCoeff.test,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma testRank_pos (hP : P ≠ 0) : 0 < testRank P := by
  obtain ⟨⟨c, i⟩, hi⟩ := Function.ne_iff.mp hP
  obtain ⟨a, ha, he⟩ := realize P (block c.1) fun _ j => if j = i then 1 else 0
  have h : Nontrivial (testSpace P) := by
    refine ⟨⟨⟨a, ha⟩, 0, fun e => hi ?_⟩⟩
    have hz : a c = 0 := congrFun (congrArg Subtype.val e) c
    simpa [he c rfl] using hz
  exact finrank_pos

private def cut (b : Fin (blocks p)) : Coeff p.k p.d →ₗ[ℂ] Coeff p.k p.d where
  toFun a c := if block c.1 = b then a c else 0
  map_add' := by intros; funext c; simp; split <;> simp
  map_smul' := by intros; funext c; simp

/-- Absorb frame scaling into coefficients, block by block. -/
private lemma decompose (v : Frame) (t : ℂ) (r : ℕ) :
    ∃ a : Fin (blocks p) → Coeff p.k p.d, (∀ b, a b ∈ testSpace P) ∧
      testFn P r (t • v) = ∑ b, columns v (cut b (a b)) := by
  choose a ha he using fun b => realize P b (fun j i =>
    (jet r (frequency j) i : ℂ) * t ^ fiberDegree j)
  refine ⟨a, ha, ?_⟩
  rw [testFn, ← map_sum]
  ext z
  rw [columns_apply, columns_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (∑ b, cut b (a b)) c = a (block c.1) c := by
    simp [Finset.sum_apply, cut]
  rw [hc, he _ c rfl, column_scale]
  simp only [testVec, ArrayCoeff.test, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, ← Finset.sum_mul]

private def sample {n : ℕ} : Option (Fin n) → Frame
| none => (0, 1)
| some i => (1, (i.val : ℂ))

open Polynomial in
private lemma interpolate {k d : ℕ} (W : Submodule ℂ (ℍ → ℂ)) (a : Coeff k d)
    (h : ∀ i : Option (Fin (total d)), columns (sample i) a ∈ W)
    (v : Frame) (hv : v = (0, 1) ∨ v.1 = 1) : columns v a ∈ W := by
  rcases hv with rfl|hv
  · exact h none
  rcases v with ⟨s, t⟩
  change s = 1 at hv
  subst s
  let x (i : Fin (total d)) : ℂ := i.val
  have hx : Function.Injective x := fun _ _ he => Fin.ext (Nat.cast_injective he)
  suffices columns (1, t) a = ∑ i, (Lagrange.basis Finset.univ x i).eval t • columns (1, x i) a by
    rw [this]
    exact W.sum_mem (fun i _ => W.smul_mem _ (h (some i)))
  ext z
  obtain ⟨f, hd, he⟩ := columns_poly a (1, 0) (0, 1) z
  have he' (u : ℂ) : columns (1, u) a z = f.eval u := by
    have hpair : ((1, 0):Frame) + u • ((0, 1):Frame) = (1, u) := by ext <;> simp
    rw [← he, hpair]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he']
  have hf := Lagrange.eq_interpolate (f := f) (s := Finset.univ) hx.injOn (by simpa)
  rw [Lagrange.interpolate_apply] at hf
  nth_rw 1 [hf]
  simp only [eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma normalize (v : Frame) :
    ∃ (t : ℂ) (w : Frame), (w = (0, 1) ∨ w.1 = 1) ∧ v = t • w := by
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · exact ⟨y, (0, 1), Or.inl rfl, by ext <;> simp [hx]⟩
  · exact ⟨x, (1, y/x), Or.inr rfl, by ext <;> simp; field_simp⟩

private def generators
    (g : Fin (blocks p) × Option (Fin (total p.d)) × Fin (testRank P)) : ℍ → ℂ :=
  columns (sample g.2.1) (cut g.1 (finBasis ℂ (testSpace P) g.2.2))

private lemma hull_le :
    testHull P ≤ Submodule.span ℂ (Set.range (generators P)) := by
  let W := Submodule.span ℂ (Set.range (generators P))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v, r⟩, rfl⟩
  obtain ⟨t, w, hw, rfl⟩ := normalize v
  change testFn P r (t • w) ∈ W
  obtain ⟨a, ha, he⟩ := decompose P w t r
  rw [he]
  refine W.sum_mem fun b _ => interpolate W _ (fun i => ?_) _ hw

  let g := (columns (sample i)).comp ((cut b).comp (testSpace P).subtype)
  change g ⟨a b, ha b⟩ ∈ W
  rw [← (finBasis ℂ (testSpace P)).sum_repr ⟨a b, ha b⟩, map_sum]
  refine W.sum_mem fun j _ => ?_
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span ⟨(b, i, j), rfl⟩)

instance finiteDimensional_testHull : FiniteDimensional ℂ (testHull P) :=
  letI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (generators P))
  Submodule.finiteDimensional_of_le (hull_le P)

/-- Gain of one depth through the block decomposition. -/
theorem finrank_testHull :
    finrank ℂ (testHull P) ≤ blocks p * (total p.d + 1) * testRank P :=
  letI := FiniteDimensional.span_of_finite ℂ (Set.finite_range (generators P))
  (Submodule.finrank_mono (hull_le P)).trans
    ((finrank_range_le_card _).trans (by simp [mul_assoc]))

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
