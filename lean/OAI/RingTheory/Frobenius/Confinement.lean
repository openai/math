module

public import OAI.Analysis.Nonarchimedean.NormedSpace.HahnBanach
public import OAI.RingTheory.Frobenius.Reindex
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Algebra

/-!
# Confinement for Frobenius-shrinking additive operators

Additive recurrences homogeneous of degree less than one under Frobenius
scaling improve certain approximations from a subfield. We show that the
error can be made at most one when the subfield is algebraically closed
or lies over a spherically complete field and the intermediate fields
containing a given finite tuple are p-spanned by that tuple.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean NormedSpace

noncomputable section

universe u v

/-- If a Frobenius-shrinking recurrence over `K` strictly improves every approximation
to `y` with error bigger than one, then `y` is within one of `K`. -/
def Confined (p : ℕ) {M : Type u} [NormedField M] (K : Subfield M) : Prop :=
  ∀ {n : ℕ} {ι : Type v} [Fintype ι] (r : ι → ℕ) (G : ι → M →+ M),
    (∀ i, r i < p ^ n) →
    (∀ i t z, G i (t ^ (p ^ n) * z) = t ^ (r i) * G i z) →
    (∀ i, Set.MapsTo (G i) K K) →
    ∀ {c}, c ∈ K → ∀ y,
    (∀ z ∈ K, 1 < ‖y - z‖ → ‖y - (c - ∑ i, G i z)‖ < ‖y - z‖) →
    ∃ z ∈ K, ‖y - z‖ ≤ 1

section AlgClosed
open Polynomial

/-- Over an algebraically closed subfield one can find an actual fixed point by
looking on `Q`-th powers. -/
theorem confined_of_isAlgClosed (p : ℕ) [NeZero p] {M : Type*} [NormedField M] (K : Subfield M)
    [IsAlgClosed K] : Confined p K := by
  intro n ι _ r G hr hG hK c hc y hy
  let a (i) : K := ⟨G i 1, hK i K.one_mem⟩
  let F : K[X] := X ^ (p ^ n) - (C ⟨c, hc⟩ - ∑ i, C (a i) * X ^ r i)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root F (by
    intro h
    have := coeff_eq_zero_of_degree_lt (p := F) (n := p ^ n) (by
      rw [h]; exact_mod_cast NeZero.pos (p ^ n))
    simp [F, finsetSum_coeff, coeff_C, NeZero.ne, coeff_X_pow,
      fun i => (hr i).ne'] at this)
  simp only [IsRoot.def, F, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum,
    eval_mul, sub_eq_zero] at ht
  have hfix : c - ∑ i, G i (t.val ^ (p ^ n)) = t.val ^ (p ^ n) := by
    simpa [fun i => show G i (t.val ^ (p ^ n)) = _ by simpa using hG i t 1, a,
      mul_comm] using (congrArg K.subtype ht.symm)
  refine ⟨_, K.pow_mem t.property (p ^ n), le_of_not_gt fun h => ?_⟩
  simpa [hfix] using hy _ (K.pow_mem t.property (p ^ n)) h

end AlgClosed

lemma pMonomial_mem_subfield {τ M : Type*} [Finite τ] [Field M] {x : τ → M} {K : Subfield M}
    (hx : ∀ i, x i ∈ K) {q : ℕ} (e : τ → Fin q) : pMonomial x e ∈ K := by
  have := Fintype.ofFinite τ
  rw [pMonomial_eq]
  exact prod_mem fun _ _ => pow_mem (hx _) _

/-! ## Finite confinement over finitely generated fields

Use spaces of polynomials of bounded multidegree over the base field
`D` and divide by a common denominator.
-/

section Box

open Submodule

variable {D M τ : Type*} [Field D] [Field M] [Algebra D M] [Fintype τ]

private abbrev generatedField (D : Type*) [Field D] [Algebra D M] (t : τ → M) :=
  Subfield.closure (Set.range (algebraMap D M) ∪ Set.range t)

variable (D) (t : τ → M)

private def box (n : ℕ) : Submodule D M :=
  span D (Set.range (pMonomial (p := n + 1) t))

private lemma box_mon {n : ℕ} (e : τ → Fin (n + 1)) : pMonomial t e ∈ box D t n :=
  subset_span ⟨e, rfl⟩

private lemma box_one (n : ℕ) : 1 ∈ box D t n := by simpa using box_mon D t (n := n) 0

variable {D t}

private lemma box_mul {x y : M} {m n} (hx : x ∈ box D t m) (hy : y ∈ box D t n) :
    x * y ∈ box D t (m + n) := by
  suffices box D t m * box D t n ≤ box D t (m + n) from this (mul_mem_mul hx hy)
  unfold box
  rw [span_mul_span]
  apply span_mono
  rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨f, rfl⟩, rfl⟩
  exact ⟨fun i => ⟨(e i).val + (f i).val, by omega⟩,
    by simp [pMonomial_eq, pow_add, Finset.prod_mul_distrib]⟩

private lemma box_pow {x : M} {n} (hx : x ∈ box D t n) (r : ℕ) :
    x ^ r ∈ box D t (r * n) := by
  induction r with
  | zero => rw [pow_zero]; exact box_one D t _
  | succ r h => rw [pow_succ, Nat.succ_mul]; exact box_mul h hx

private lemma box_mem {x : M} {n} (hx : x ∈ box D t n) : x ∈ generatedField D t := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨_, rfl⟩ := hx
    exact pMonomial_mem_subfield (fun i => Subfield.subset_closure (.inr ⟨i, rfl⟩)) _
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul a _ _ h =>
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (.inl ⟨a, rfl⟩)) h

private lemma exists_denominator {x : M} (hx : x ∈ generatedField D t) :
    ∃ n, ∃ d ∈ box D t n, d ≠ 0 ∧ d * x ∈ box D t n := by
  classical
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    refine ⟨1, 1, box_one D t _, one_ne_zero, ?_⟩
    rw [one_mul]
    rcases hx with (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · simpa [Algebra.smul_def] using Submodule.smul_mem _ a (box_one D t 1)
    · simpa [pMonomial_single] using box_mon D t (n := 1) (Pi.single i 1)
  | one => exact ⟨0, 1, box_one D t _, one_ne_zero, by rw [mul_one]; exact box_one D t _⟩
  | neg _ _ h =>
    obtain ⟨n, d, hd, h0, h⟩ := h
    exact ⟨n, d, hd, h0, by rw [mul_neg]; exact neg_mem h⟩
  | inv x _ h =>
    by_cases hx : x = 0
    · simpa [hx] using h
    obtain ⟨_, _, hd, h0, h⟩ := h
    exact ⟨_, _, h, mul_ne_zero h0 hx, by rwa [mul_inv_cancel_right₀ hx]⟩
  | add x y _ _ h g =>
    obtain ⟨_, d, hd, h0, h⟩ := h
    obtain ⟨_, e, he, g0, g⟩ := g
    exact ⟨_, _, box_mul hd he, mul_ne_zero h0 g0, by
      rw [show d * e * (x + y) = (d * x) * e + d * (e * y) by ring]
      exact add_mem (box_mul h he) (box_mul hd g)⟩
  | mul _ _ _ _ h g =>
    obtain ⟨_, _, hd, h0, h⟩ := h
    obtain ⟨_, _, he, g0, g⟩ := g
    exact ⟨_, _, box_mul hd he, mul_ne_zero h0 g0, by rw [mul_mul_mul_comm]; exact box_mul h g⟩

private lemma exists_common_denominator {s : Set M} (hs : s.Finite) (h : s ⊆ generatedField D t) :
    ∃ n, ∃ d ∈ box D t n, d ≠ 0 ∧ ∀ x ∈ s, d * x ∈ box D t n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, 1, box_one D t _, one_ne_zero, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨_, d, hd, h0, g⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨_, e, he, g0, ha⟩ := exists_denominator (h (Set.mem_insert a s))
    refine ⟨_, _, box_mul hd he, mul_ne_zero h0 g0, ?_⟩
    rintro x (rfl | hx)
    · rw [mul_assoc]; exact box_mul hd ha
    · rw [mul_right_comm]; exact box_mul (g x hx) he

variable {β : Type*} [Finite β] {b : β → D}

/-- Degree calculation. It suffices to clear `G` on finitely many low-degree
monomials. -/
private lemma map_box {d : M} {n r Q : ℕ} (hQ : 0 < Q) (hb : IsPSpanning Q b)
    (G : M →+ M) (hG : ∀ a z, G (a ^ Q * z) = a ^ r * G z)
    (low : ∀ (i : β → Fin Q) (e : τ → Fin Q), d * G (pMonomial b i • pMonomial t e) ∈ box D t n)
    {x} (hx : x ∈ box D t (Q * n)) : d * G x ∈ box D t (r * n + n) := by
  suffices ∀ a : D, d * G (a • x) ∈ box D t (r * n + n) by simpa using this 1
  induction hx using span_induction with
  | zero => simp
  | add _ _ _ _ h g =>
    intro a
    rw [smul_add, map_add, mul_add]
    exact add_mem (h _) (g _)
  | smul _ _ _ h =>
    intro a
    rw [smul_smul]
    exact h _
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    let u (j : τ) : Fin (n + 1) := ⟨(e j).val / Q, by
      have := Nat.div_le_div_right (c := Q) (Nat.le_of_lt_succ (e j).isLt)
      rw [Nat.mul_div_cancel_left _ hQ] at this
      omega⟩
    let v (j : τ) : Fin Q := ⟨(e j).val % Q, Nat.mod_lt _ hQ⟩
    have split : pMonomial t e = pMonomial t u ^ Q * pMonomial t v := by
      simp only [pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_mul', ← pow_add]
      exact congrArg _ (Nat.div_add_mod _ _).symm
    intro a
    have := Fintype.ofFinite (β → Fin Q)
    obtain ⟨c, rfl⟩ := hb a
    rw [pSum_eq, Finset.sum_smul, map_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [split, mul_smul_mul_comm, ← smul_pow, hG, mul_left_comm]
    exact box_mul (box_pow (Submodule.smul_mem _ _ (box_mon D t u)) _) (low i v)

/-- A finite list of Frobenius-shrinking operators preserving a
finitely generated field `D(t)` also preserves a finite-dimensional space
`W = d^{-Q} box(Q n)` (division by fixed denominator) containing any given `c`.
Here `d` is chosen to clear finitely many low-degree images and `c` into
`box(n)`. Stability follows since, for `z ∈ W`,

`d^Q G(z) = d^(Q-1-r) (d G(d^Q z))`

and by `map_box` the RHS has factors of degrees
`≤ (Q-1-r) n` and `≤ r n + n`. -/
private lemma stable_finiteDimensional {Q : ℕ} (hQ : 0 < Q) (hb : IsPSpanning Q b)
    {ι : Type*} [Finite ι] (r : ι → ℕ) (G : ι → M →+ M) (hr : ∀ i, r i < Q)
    (hG : ∀ i a z, G i (a ^ Q * z) = a ^ (r i) * G i z)
    (hst : ∀ i, Set.MapsTo (G i) (generatedField D t) (generatedField D t))
    {c : M} (hc : c ∈ generatedField D t) :
    ∃ W : Submodule D M, W.FG ∧ (W : Set M) ⊆ generatedField D t ∧ c ∈ W ∧
      ∀ i, Set.MapsTo (G i) W W := by
  let low (j : ι × (β → Fin Q) × (τ → Fin Q)) := G j.1 (pMonomial b j.2.1 • pMonomial t j.2.2)
  obtain ⟨n, d, hd, h0, clear⟩ := exists_common_denominator ((Set.finite_range low).insert c) (by
    refine Set.insert_subset hc (Set.range_subset_iff.mpr fun _ => hst _ ?_)
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩))
      (pMonomial_mem_subfield (fun i => Subfield.subset_closure (.inr ⟨i, rfl⟩)) _))
  let W := (box D t (Q * n)).map (LinearMap.mulLeft D (d ^ Q)⁻¹)
  have hW (z) (hz : d ^ Q * z ∈ box D t (Q * n)) : z ∈ W :=
    mem_map.mpr ⟨_, hz, inv_mul_cancel_left₀ (pow_ne_zero _ h0) _⟩
  refine ⟨W, (fg_span (Set.finite_range _)).map _, ?_, hW c ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact mul_mem (inv_mem (pow_mem (box_mem hd) Q)) (box_mem hx)
  · rw [show Q = Q - 1 + 1 by omega, pow_succ, mul_assoc, Nat.succ_mul]
    exact box_mul (box_pow hd _) (clear _ (Set.mem_insert ..))
  · intro i z hz
    have hz' : d ^ Q * z ∈ box D t (Q * n) := by
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      rwa [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ (pow_ne_zero _ h0)]
    have key := map_box hQ hb _ (hG i)
      (fun j e => clear _ (.inr ⟨(i, j, e), rfl⟩)) hz'
    apply hW
    rw [show Q = Q - 1 - r i + (1 + r i) by have := hr i; omega,
      pow_add, pow_add, pow_one, mul_assoc, mul_assoc, ← hG i,
      Nat.add_mul, Nat.add_mul, one_mul, Nat.add_comm n]
    exact box_mul (box_pow hd _) key

end Box

/-- Confinement over a spherically complete base `D`, if all intermediate
fields containing `x` are p-spanned by `x`.

Given the recurrence, we first pass to a stable finitely generated intermediate field;
within that we can further confine to a finite-dimensional space. -/
theorem confined_of_spanning {D M : Type*}
    [NormedField D] [NormedField M] [NormedAlgebra D M]
    [IsUltrametricDist D] [SphericallyComplete D] [IsUltrametricDist M]
    {p : ℕ} [Fact p.Prime] [CharP D p] [CharP M p]
    {K : Subfield M} (hD : Set.range (algebraMap D M) ⊆ K)
    {β : Type*} [Finite β] {b : β → D} (hb : IsPSpanning p b)
    {τ : Type*} [Finite τ] {x : τ → M} (hx : ∀ j, x j ∈ K)
    (hspan : ∀ L : Subfield M, Set.range (algebraMap D M) ⊆ L → L ≤ K →
      ∀ h : ∀ j, x j ∈ L, IsPSpanning p (fun j => (⟨x j, h j⟩ : L))) :
    Confined p K := by
  intro n ι _ r G hr hG hK c hc y hy
  let low (j : ι × (τ → Fin (p ^ n))) := G j.1 (pMonomial x j.2)
  let s := insert c (Set.range x ∪ Set.range low)
  have hs : s ⊆ K :=
    Set.insert_subset hc (Set.union_subset (Set.range_subset_iff.mpr hx)
      (Set.range_subset_iff.mpr fun j => hK j.1 (pMonomial_mem_subfield hx _)))
  let : Fintype s := (((Set.finite_range x).union (Set.finite_range low)).insert c).fintype
  let L := generatedField D (Subtype.val : s → M)
  have le : L ≤ K := Subfield.closure_le.mpr
    (Set.union_subset hD (Set.range_subset_iff.mpr fun z => hs z.property))
  have inclusion : s ⊆ L := fun z hz => Subfield.subset_closure (.inr ⟨⟨z, hz⟩, rfl⟩)
  specialize hspan L (fun _ hz => Subfield.subset_closure (.inl hz)) le
    (fun j => inclusion (.inr (.inl ⟨j, rfl⟩)))
  have stable (i) : Set.MapsTo (G i) L L := by
    intro z hz
    obtain ⟨a, ha⟩ := hspan.pow n (⟨z, hz⟩ : L)
    have := Fintype.ofFinite (τ → Fin (p ^ n))
    rw [show z = L.subtype _ from congrArg L.subtype ha.symm,
      map_pSum, pSum_eq, map_sum]
    apply L.sum_mem
    intro e _
    rw [hG]
    exact mul_mem (pow_mem (a e).property _) (inclusion (.inr (.inr ⟨(i, e), rfl⟩)))
  obtain ⟨W, fg, sub, cW, st⟩ := stable_finiteDimensional (NeZero.pos _) (hb.pow n) r G hr hG stable
    (inclusion (Set.mem_insert ..))
  have := Module.Finite.iff_fg.mpr fg
  have := finiteDimensional_sphericallyComplete D W
  obtain ⟨z, best⟩ := SphericallyComplete.exists_best_approximation
    (f := fun z : W => z.val) (fun _ _ => rfl) y
  have hz := le (sub z.property)
  refine ⟨z, hz, le_of_not_gt fun h => (hy z hz h).not_ge ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact best ⟨_, W.sub_mem cW (W.sum_mem fun i _ => st i z.property)⟩

end

end OAI.RingTheory.Frobenius
