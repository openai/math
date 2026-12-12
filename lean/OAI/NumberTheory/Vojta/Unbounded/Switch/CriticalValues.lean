module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import all OAI.NumberTheory.Vojta.Geometry.LogDifferential.Elimination
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot
import OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Critical

open Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra R K]
  {O : ValuationSubring K}

section

variable [IsAlgClosed K] (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
  {p : R[X]} {x y : K}
  (h : ∀ z : K, aeval z p.derivative = 0 → O.valuation (x - y) ≤ O.valuation (x - z))
include hv h

private lemma coeff_le (i : ℕ) :
    O.valuation ((taylor y (p.map (algebraMap R K))).coeff (i + 1) * (x - y) ^ i) ≤
      O.valuation (aeval x p.derivative) := by
  let q := (taylor y (p.map (algebraMap R K))).derivative
  have he (z) : q.eval z = aeval (y + z) p.derivative := by
    unfold q
    rw [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, derivative_map, ← taylor_apply, taylor_eval,
      eval_map_algebraMap, add_comm z y]
  have hd z (hz : q.eval z = 0) : O.valuation (x - y) ≤ O.valuation (x - y - z) := by
    rw [he] at hz
    rw [sub_sub]
    exact h _ hz
  have := OAI.NumberTheory.Vojta.Geometry.Dlog.IsLog.coeff_bound q _ hd i
  rwa [coeff_derivative, mul_right_comm, map_mul, hv, mul_one, he, add_sub_cancel] at this

/-- Mean-value bound provided there are no critical points closer than `y` to `x`. -/
private lemma mean :
    O.valuation (aeval x p - aeval y p) ≤
      O.valuation (aeval x p.derivative) * O.valuation (x - y) := by
  rw [← eval_map_algebraMap p x, ← taylor_eval_sub y, eval_eq_sum_range,
    Finset.sum_range_succ', pow_zero, mul_one, taylor_coeff_zero, eval_map_algebraMap,
    add_sub_cancel_right]
  refine O.valuation.map_sum_le fun i _ => ?_
  rw [pow_succ, ← mul_assoc, map_mul]
  exact mul_le_mul' (coeff_le hv h i) le_rfl

end

private lemma monic_derivative [Algebra ℚ R] [Nontrivial R] {p : R[X]}
    (hm : p.Monic) (hn : 0 < p.natDegree) :
    ∃ q : R[X], q.Monic ∧ q.natDegree = p.natDegree - 1 ∧
      ∀ z : K, aeval z q = 0 ↔ aeval z p.derivative = 0 := by
  let c := algebraMap ℚ R (p.natDegree : ℚ)⁻¹
  have hc : c * p.natDegree = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀, map_one]
    exact Nat.cast_ne_zero.mpr hn.ne'
  have h : (C c * p.derivative).IsMonicOfDegree (p.natDegree - 1) := by
    rw [isMonicOfDegree_iff]
    refine ⟨(natDegree_C_mul_le ..).trans (natDegree_derivative_le _), ?_⟩
    rw [coeff_C_mul, coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hn,
      hm.coeff_natDegree, one_mul, hc]
  refine ⟨_, h.monic, h.natDegree_eq, fun z => ?_⟩
  rw [map_mul, aeval_C, mul_eq_zero, or_iff_right]
  exact ((IsUnit.of_mul_eq_one _ hc).map _).ne_zero

/-- A polynomial capturing images under `p` of roots of `q`. We use charpoly of
multiplication by `p` in `R[X]/q`; only need root inclusion, not multiplicities. -/
private lemma exists_image_poly [Nontrivial R] (p : R[X]) {q : R[X]} (hm : q.Monic) :
    ∃ g : R[X], g.Monic ∧ g.natDegree = q.natDegree ∧
      ∀ z : K, aeval z q = 0 → aeval (aeval z p) g = 0 := by
  have := hm.free_adjoinRoot
  have := hm.finite_adjoinRoot
  refine ⟨_, (Algebra.lmul R _ (AdjoinRoot.mk q p)).charpoly_monic, ?_, fun z hz => ?_⟩
  · rw [LinearMap.charpoly_natDegree, (AdjoinRoot.powerBasis' hm).finrank,
      AdjoinRoot.powerBasis'_dim]
  · let f := AdjoinRoot.liftAlgHom q (Algebra.ofId R K) z hz
    have he : f (AdjoinRoot.mk q p) = aeval z p := AdjoinRoot.liftAlgHom_mk ..
    rw [← he, aeval_algHom_apply, Algebra.aeval_self_charpoly_lmul, map_zero]

section

variable [Algebra ℚ R] [Nontrivial R]
  (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
include hv

/-- Near-root lemma variant with an open-ball threshold. Descend through normalized
derivatives as long as the next derivative also has a root in this ball. At the last
step apply `mean`. -/
private lemma near_root [IsAlgClosed K] {p : R[X]} (hm : p.Monic)
    {x y a : K} (hy : aeval y p = 0)
    (hlt : O.valuation (x - y) < O.valuation a) :
    ∃ q : R[X], q.Monic ∧ 0 < q.natDegree ∧ q.natDegree ≤ p.natDegree ∧
      O.valuation (aeval x q) < O.valuation (aeval x q.derivative * a) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p y with
  | h n ih =>
    have hpos : 0 < p.natDegree := hm.natDegree_pos.mpr (by rintro rfl; simp at hy)
    by_cases h : ∀ z : K, aeval z p.derivative = 0 → O.valuation a ≤ O.valuation (x - z)
    · have hnz : aeval x p.derivative ≠ 0 := by
        intro he
        have := hlt.trans_le (h x he)
        simp at this
      refine ⟨p, hm, hpos, hn.le, ?_⟩
      have := mean hv (x := x) (y := y) (fun z hz => hlt.le.trans (h z hz))
      rw [hy, sub_zero] at this
      rw [map_mul]
      exact this.trans_lt (mul_lt_mul_of_pos_left hlt (O.valuation.pos_iff.mpr hnz))
    · push Not at h
      obtain ⟨z, hz, hxz⟩ := h
      obtain ⟨q, hq, hqn, hqr⟩ := monic_derivative (K := K) hm hpos
      have hd : q.natDegree < n := by omega
      obtain ⟨r, hr, hrpos, hrle, hrlt⟩ := ih _ hd hq ((hqr z).mpr hz) hxz rfl
      exact ⟨r, hr, hrpos, hrle.trans hd.le, hrlt⟩

private lemma closed [IsAlgClosed K]
    {p : R[X]} (hm : p.Monic) (hn : 2 ≤ p.natDegree) {x : K}
    (hnz : aeval x p.derivative ≠ 0) (hlt : O.valuation (aeval x p.derivative) < 1) :
    ∃ g : R[X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree < p.natDegree ∧
      O.valuation (aeval (aeval x p) g) <
        O.valuation (aeval (aeval x p) g.derivative * aeval x p.derivative) := by
  obtain ⟨q, hq, hqn, hqr⟩ := monic_derivative (K := K) hm (by omega)
  -- Nearest critical point.
  have hne : q.aroots K ≠ 0 := by
    rw [← Multiset.card_pos, aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      hq.natDegree_map]
    omega
  obtain ⟨y, hy, hmin⟩ := Multiset.exists_min_image (fun z => O.valuation (x - z)) hne
  have h z (hz : aeval z p.derivative = 0) :
      O.valuation (x - y) ≤ O.valuation (x - z) :=
    hmin _ (mem_aroots'.mpr ⟨(hq.map _).ne_zero, (hqr _).mpr hz⟩)
  -- The leading-coefficient instance gives |x-y| < 1; `mean` gives stricter
  -- proximity of y's critical value than the derivative threshold at x.
  have hs : O.valuation (x - y) < 1 := by
    have hc := coeff_le hv h (p.natDegree - 1)
    rw [Nat.sub_add_cancel (by omega), ← hm.natDegree_map (algebraMap R K),
      coeff_taylor_natDegree, (hm.map _).leadingCoeff, one_mul, map_pow] at hc
    exact lt_of_not_ge fun hs => (hc.trans_lt hlt).not_ge (one_le_pow₀ hs)
  have hnear := (mean hv h).trans_lt (mul_lt_of_lt_one_right (O.valuation.pos_iff.mpr hnz) hs)
  -- Descend from a polynomial capturing critical values.
  obtain ⟨r, hr, hrn, hrr⟩ := exists_image_poly (K := K) p hq
  obtain ⟨g, hg, hgpos, hgle, hglt⟩ := near_root hv hr (hrr y (mem_aroots'.mp hy).2) hnear
  exact ⟨g, hg, hgpos, by omega, hglt⟩

end

/-- Suppose `p` is monic over a ℚ-algebra, and evaluate in a valued field where
positive integers have value one. If the derivative is small but nonzero, some
lower-degree monic polynomial provides a gain: its logarithmic derivative at
`p(x)`, multiplied by `p'(x)`, has value > 1 (formulated after clearing denominators,
so also allowing the lower-degree polynomial to have a simple zero there).
-/
public theorem exists_monic_lower_degree [Algebra ℚ R]
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    {p : R[X]} (hm : p.Monic) (hn : 2 ≤ p.natDegree) {x : K}
    (hnz : aeval x p.derivative ≠ 0) (hlt : O.valuation (aeval x p.derivative) < 1) :
    ∃ g : R[X], g.Monic ∧ 0 < g.natDegree ∧ g.natDegree < p.natDegree ∧
      O.valuation (aeval (aeval x p) g) <
        O.valuation (aeval (aeval x p) g.derivative * aeval x p.derivative) := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  -- Extend to the algebraic closure.
  let f := IsScalarTower.toAlgHom R K (AlgebraicClosure K)
  obtain ⟨w, hw⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension f.toRingHom O
  have he : O.valuation.IsEquiv (w.valuation.comap f.toRingHom) := by
    refine Valuation.isEquiv_iff_val_le_one.mpr fun {z} => ?_
    rw [Valuation.comap_apply, w.valuation_le_one_iff, O.valuation_le_one_iff, ← hw]
    exact ValuationSubring.mem_comap
  have hv' (i : ℕ) : w.valuation ((i : AlgebraicClosure K) + 1) = 1 := by
    simpa only [Valuation.comap_apply, map_add, map_natCast, map_one] using
      he.eq_one_iff_eq_one.mp (hv i)
  have hnz' : aeval (f x) p.derivative ≠ 0 := by
    rwa [aeval_algHom_apply, _root_.map_ne_zero]
  have hlt' : w.valuation (aeval (f x) p.derivative) < 1 := by
    rw [aeval_algHom_apply]
    exact he.lt_one_iff_lt_one.mp hlt
  obtain ⟨g, hg, hgpos, hgn, hglt⟩ := closed hv' hm hn hnz' hlt'
  refine ⟨g, hg, hgpos, hgn, he.lt_iff_lt.mpr ?_⟩
  simp only [aeval_algHom_apply f, ← map_mul f] at hglt
  exact hglt

end OAI.NumberTheory.Vojta.Unbounded.Switch.Critical
