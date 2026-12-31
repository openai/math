module

public import OAI.NumberTheory.Langlands.OC.BudgetApprox
import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize

/-!
Coherent shifts of equal-degree divisors by global scalars.

Given an additive family of degree-zero ordinary budgets indexed by
the reals, produce budgeted nonzero scalar sequences multiplicative
under addition (equalities required only eventually). Over rational
indices by a simple diagonalization and over real indices by a Hamel
basis. No saturation beyond our ordinary scale's countable incompleteness.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open Divisor


variable {s : Scale} {F : LField}

private theorem pow_aux {m : Divisor s F} {x : s.ι → F} (h : (Mat.scalar x).Budget m)
    (n : ℕ) : (Mat.scalar (x ^ n)).Budget (n • m) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact Mat.budget_scalar_const s 1
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.scalar_mul h

private theorem zpow_aux {m : Divisor s F} {x : s.ι → F} (h : (Mat.scalar x).Budget m)
    (hm : m.deg = 0) (hx : ∀ i, x i ≠ 0)
    (z : ℤ) : (Mat.scalar (x ^ z)).Budget (z • m) := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using pow_aux h n
  · have hi := h.admissible.budget_inv
    rw [h.eq (Mat.scalar_ne (.of_forall hx)) hm.le] at hi
    simpa [inv_pow] using pow_aux hi n

private def step (q : ℚ) (n : ℕ) : ℤ := q.num * ↑(n.factorial / q.den)

private theorem step_val (q : ℚ) {n : ℕ} (hn : q.den ≤ n) :
    (step q n : ℚ) = q * ↑n.factorial := by
  have hd := Nat.dvd_factorial q.den_pos hn
  unfold step
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd (by positivity)]
  rw [mul_div_left_comm, q.num_div_den, mul_comm]

/-- Given countably many real arrays, each tending to zero in i
at all sufficiently large n, take a diverging n(i) preserving all these. -/
private theorem stagger (s : Scale) (f : ℚ → ℕ → s.ι → ℝ)
    (h : ∀ q n, q.den ≤ n → Tendsto (f q n) s.U (𝓝 0)) :
    ∃ r : s.ι → ℕ, Tendsto r s.U atTop ∧
      ∀ q, Tendsto (fun i => f q (r i) i) s.U (𝓝 0) := by
  classical
  obtain ⟨a, ha⟩ := exists_surjective_nat ℚ
  let P (i : s.ι) (n : ℕ) :=
    ∀ k ∈ Finset.range n, (a k).den ≤ n → dist (f (a k) n i) 0 < 1 / (n + 1)
  have hp (n) : ∀ᶠ i in s.U, P i n := by
    apply (eventually_all_finset ..).mpr
    intro k _
    by_cases hc : (a k).den ≤ n
    · exact ((Metric.tendsto_nhds.mp (h _ _ hc)) _ (by positivity)).mono fun _ hi _ => hi
    · exact .of_forall fun _ hh => (hc hh).elim
  let r (i) := Nat.findGreatest (P i) (s.D i)
  have hr : Tendsto r s.U atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hp n, tendsto_atTop.mp s.grows n] with i hi hD
    exact Nat.le_findGreatest hD hi
  refine ⟨r, hr, fun q => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨k, rfl⟩ := ha q
  have he : Tendsto (fun i => 1 / ((r i : ℝ) + 1)) s.U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr
  filter_upwards [hr.eventually (eventually_gt_atTop k),
    tendsto_atTop.mp hr (a k).den, he.eventually (gt_mem_nhds hε), hp 0] with i hk hd he h0
  have g : P i (r i) := Nat.findGreatest_spec (Nat.zero_le _) h0
  exact (g _ (Finset.mem_range.mpr hk) hd).trans he

-- Pointwise scalar log formula is immediate at a given index.
private theorem across {x y : s.ι → F} {i} (h : x i = y i) :
    (Mat.scalar x).logSize i = (Mat.scalar y).logSize i := by
  funext v
  rw [Mat.logSize_scalar, Mat.logSize_scalar, h]

variable [AdeleBoxBound]

private theorem coherentRat (d : ℚ →+ Divisor s F)
    (hd : ∀ q, (d q).deg = 0) :
    ∃ x : ℚ → s.ι → F, (∀ q i, x q i ≠ 0) ∧
      (∀ q, (Mat.scalar (x q)).Budget (d q)) ∧
      x 0 = 1 ∧ ∀ q q', ∀ᶠ i in s.U, x (q + q') i = x q i * x q' i := by
  let u (n : ℕ) : ℚ := (↑n.factorial)⁻¹
  choose y hy hg using fun n => exists_scalar (hd (u n)).ge
  let z (q : ℚ) (n) := y n ^ step q n
  have hz q n i : z q n i ≠ 0 := zpow_ne_zero _ (hy n i)
  have hb q n (hn : q.den ≤ n) : (Mat.scalar (z q n)).Budget (d q) := by
    have h := zpow_aux (hg n) (hd _) (hy n) (step q n)
    rw [← map_zsmul, zsmul_eq_mul, step_val q hn] at h
    simpa [u, (Nat.factorial_pos n).ne'] using h
  let f q n i := total |(Mat.scalar (z q n)).logSize i - (d q).rep i|
  obtain ⟨r, hr, hf⟩ := stagger s f fun q n hn => by
    have h := hb q n hn
    exact (h.admissible.rep.eq (d q).isRep).mp
      (h.eq (Mat.scalar_ne (.of_forall (hz q n))) (hd q).le)
  let x (q : ℚ) i := z q (r i) i
  refine ⟨x, fun _ _ => hz _ _ _, fun q => ⟨rfl, _, ?_, Mat.fits_logSize _⟩, ?_, ?_⟩
  · have h : Rep 0 ((Mat.scalar (x q)).logSize - (d q).rep) := by
      apply rep_zero
      · exact (d q).isRep.valid.raster.mono fun i hi => by
          rw [Pi.sub_apply, sub_eq_add_neg]
          exact ((Mat.scalar (x q)).raster_logSize i).add hi.neg
      · refine (hf q).congr fun i => ?_
        unfold f
        rw [across (show z q (r i) i = x q i from rfl)]
        rfl
    simpa using h.add (d q).isRep
  · funext i; simp [x, z, step]
  · intro q p
    filter_upwards [tendsto_atTop.mp hr q.den, tendsto_atTop.mp hr p.den,
      tendsto_atTop.mp hr (q+p).den] with i hq hp hsum
    have he : step (q+p) (r i) = step q (r i) + step p (r i) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, step_val q hq, step_val p hp, step_val _ hsum, add_mul]
    simp only [x, z, he, Pi.pow_apply]
    exact zpow_add₀ (hy _ _) _ _

theorem coherentScalar (d : ℝ →+ Divisor s F)
    (hd : ∀ a, (d a).deg = 0) :
    ∃ x : ℝ → s.ι → F, (∀ a i, x a i ≠ 0) ∧
      (∀ a, (Mat.scalar (x a)).Budget (d a)) ∧
      x 0 = 1 ∧ ∀ a b, ∀ᶠ i in s.U, x (a + b) i = x a i * x b i := by
  classical
  let B := Module.Free.chooseBasis ℚ ℝ
  let r j : ℚ →+ ℝ :=
    { toFun := fun q => q • B j
      map_zero' := zero_smul _ _
      map_add' := fun _ _ => add_smul .. }
  choose y hy hb h0 ha using fun j => coherentRat (d.comp (r j)) (fun q => hd _)
  let spt a := (B.repr a).support
  let x (a : ℝ) := ∏ j ∈ spt a, y j (B.repr a j)
  refine ⟨x, fun a i => ?_, fun a => ?_, by simp [x, spt], ?_⟩
  · unfold x
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hy _ _ _
  · have key (t) : (Mat.scalar (∏ j ∈ t, y j (B.repr a j))).Budget
        (d (∑ j ∈ t, B.repr a j • B j)) := by
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, map_zero]
        exact Mat.budget_scalar_const s 1
      | @insert j t h ih =>
        rw [Finset.prod_insert h, Finset.sum_insert h, map_add]
        exact (hb _ _).scalar_mul ih
    have he : ∑ j ∈ spt a, B.repr a j • B j = a := B.linearCombination_repr a
    simpa only [he] using key (spt a)
  · intro a b
    let t := spt (a+b) ∪ (spt a ∪ spt b)
    have pad z (h : spt z ⊆ t) : x z = ∏ j ∈ t, y j (B.repr z j) := by
      apply Finset.prod_subset h
      intro j _ hj
      rw [Finsupp.notMem_support_iff.mp hj, h0]
    have h : ∀ᶠ i in s.U, ∀ j ∈ t, y j (B.repr a j + B.repr b j) i =
        y j (B.repr a j) i * y j (B.repr b j) i :=
      (eventually_all_finset ..).mpr fun _ _ => ha _ _ _
    filter_upwards [h] with i hi
    rw [pad (a+b) Finset.subset_union_left, pad a, pad b, Finset.prod_apply,
      Finset.prod_apply, Finset.prod_apply, ← Finset.prod_mul_distrib, map_add]
    · exact Finset.prod_congr rfl hi
    · exact Finset.subset_union_right.trans Finset.subset_union_right
    · exact Finset.subset_union_left.trans Finset.subset_union_right

end OAI.NumberTheory.Langlands.OC
