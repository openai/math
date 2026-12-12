module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Elimination for log differentials over a valued field

The main local lemma for isometry, formulated with a log symbol so
it can also track residues.

Setup: algebraically closed valued extension K of a trivially valued
field k of characteristic zero. Let L(x) be dlog(x) (relative to k),
optionally decorated with extra data such as a residue. L must take
values in a module over the valuation ring and obey the log rules:

* multiplicative to additive on nonzero elements, L(0)=0,
* xL(x) additive on the valuation ring.

If an integral linear combination of L-symbols has differential part
in the K-linear span of the dlogs of a subfield E over k, we can rewrite it
as an **integral** combination of L-symbols of elements of E.

Key steps:

1. Algebraic. Induction on degree for an algebraic x. We do an integral
   implicit differentiation of the minimal polynomial; for this to work
   we center it at a point y that is zero or of lower degree, sufficiently
   close to x (take one closest among 0 and all critical points). The necessary
   valuation bound for coefficients comes from splitting the derivative.
2. Transcendental. For E(x), by factoring, we need besides symbols from E
   only L(x-y) for algebraic y. These give a chain of one-generator extensions
   (a closer y also takes care of a farther y), and are detected at differential
   level. This eliminates one transcendental at a time.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Dlog

open Polynomial

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M]

/-- Log rules for a symbol over a valuation ring. -/
structure IsLog (O : ValuationSubring K) [Module O M] (l : K → M) : Prop where
  zero : l 0 = 0
  mul {x y} : x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y
  add (x y : O) : (x + y) • l (x + y : O) = x • l x + y • l y

variable {O : ValuationSubring K} [Module O M] {l : K → M}

namespace IsLog

variable (hl : IsLog O l)
include hl

private lemma one : l 1 = 0 := by
  simpa using hl.mul one_ne_zero one_ne_zero

private lemma pow {x} (hx : x ≠ 0) (i : ℕ) : l (x ^ i) = i • l x := by
  induction i with
  | zero => rw [pow_zero, hl.one, zero_smul]
  | succ i ih => rw [pow_succ, hl.mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]

private def scaled (hl : IsLog O l) (t : K) : O →+ M where
  toFun x := x • l x + x • l t
  map_zero' := by simp
  map_add' x y := by rw [hl.add, add_smul, add_add_add_comm]

private lemma scaled_apply {t} (ht : t ≠ 0) (x) :
    hl.scaled t x = x • l ((x : K) * t) := by
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero]
  · rw [hl.mul (by simpa using hx) ht, smul_add]
    rfl

private lemma mem_step (S : Submodule O M) (x y : K)
    (h : O.valuation y ≤ O.valuation x)
    (hy : l y ∈ S) (hr : l (x - y) ∈ S) : l x ∈ S := by
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  obtain ⟨a, rfl⟩ := (O.valuation_le_iff _ _).mp h
  have e := map_add (hl.scaled x) a (1 - a)
  rw [add_sub_cancel, hl.scaled_apply hx, hl.scaled_apply hx, hl.scaled_apply hx] at e
  simp only [OneMemClass.coe_one, one_mul, one_smul, AddSubgroupClass.coe_sub, sub_mul] at e
  rw [e]
  exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hr)

private lemma mem_mul {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x * y) ∈ S := by
  by_cases h : x * y = 0
  · rw [h, hl.zero]
    exact zero_mem _
  rw [hl.mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact S.add_mem hx hy

private lemma mem_div {S : Submodule O M} {x y : K} (hx : l x ∈ S) (hy : l y ∈ S) :
    l (x / y) ∈ S := by
  rw [div_eq_mul_inv]
  apply hl.mem_mul hx
  by_cases h : y = 0
  · rw [h, inv_zero, hl.zero]
    exact zero_mem _
  have he : l y⁻¹ = -l y := by
    rw [eq_neg_iff_add_eq_zero, ← hl.mul (inv_ne_zero h) h, inv_mul_cancel₀ h, hl.one]
  rw [he]
  exact S.neg_mem hy

omit hl in
@[elab_as_elim]
private lemma split_induction [IsAlgClosed K] {motive : K[X] → Prop}
    (constant : ∀ c, motive (C c)) (step : ∀ p z, motive p → motive (p * (X - C z)))
    (p) : motive p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  induction p.roots using Multiset.induction with
  | empty => simpa using constant p.leadingCoeff
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - _), ← mul_assoc]
    exact step _ _ ih

omit hl in
private lemma coeff_bound [IsAlgClosed K] (p : K[X]) (r : K)
    (h : ∀ z, p.eval z = 0 → O.valuation r ≤ O.valuation (r - z)) (i : ℕ) :
    O.valuation (p.coeff i * r ^ i) ≤ O.valuation (p.eval r) := by
  induction p using split_induction generalizing i with
  | constant c => cases i <;> simp
  | step p z ih =>
    have hr := h z (by simp)
    have hz : O.valuation z ≤ O.valuation (r - z) := by
      simpa only [sub_sub_cancel] using O.valuation.map_sub_le hr le_rfl
    specialize ih (fun y hy => h y (by rw [eval_mul, hy, zero_mul]))
    rw [eval_mul, eval_sub, eval_X, eval_C, map_mul _ (eval r p)]
    cases i with
    | zero =>
      simpa [O.valuation.map_neg] using mul_le_mul' (ih 0) hz
    | succ i =>
      rw [coeff_mul_X_sub_C, sub_mul]
      apply O.valuation.map_sub_le
      · rw [pow_succ, ← mul_assoc, map_mul]
        exact mul_le_mul' (ih i) hr
      · rw [mul_right_comm, map_mul]
        exact mul_le_mul' (ih _) hz

-- Logarithmic implicit differentiation with bounded coefficients.
-- Assume p(r)=0, r p'(r) ≠ 0; normalize terms aᵢ = pᵢ rⁱ / (r p'(r)).
-- Then Σ aᵢ = 0 and Σ i aᵢ = 1, and all aᵢ are integral provided
-- r stays at distance ≥ |r| from all roots of p'. This integrality follows
-- from coeff_bound applied to p': |i aᵢ| ≤ 1.
-- The log rules give Σ aᵢ L(pᵢ) + L(r) = 0.
private lemma implicit_step [IsAlgClosed K] (S : Submodule O M)
    (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)
    (p : K[X]) (r : K) (hr : r ≠ 0) (hp : p.eval r = 0)
    (hd : (derivative p).eval r ≠ 0)
    (hc : ∀ z, (derivative p).eval z = 0 → O.valuation r ≤ O.valuation (r - z))
    (hs : ∀ i, l (p.coeff i) ∈ S) :
    l r ∈ S := by
  let t := (derivative p).eval r * r
  have ht : t ≠ 0 := mul_ne_zero hd hr
  let a (i) := p.coeff i * r ^ i / t
  have h0 : ∑ i ∈ p.support, a i = 0 := by
    unfold a
    rw [eval_eq_sum, sum_def] at hp
    rw [← Finset.sum_div, hp, zero_div]
  have ha (i : ℕ) (hi : i ≠ 0) : a i ∈ O := by
    obtain _ | i := i
    · contradiction
    have h := coeff_bound (derivative p) r hc i
    rw [coeff_derivative, mul_right_comm _ (_ + 1), map_mul, hv, mul_one] at h
    rw [← O.valuation_le_one_iff]
    unfold a
    rw [map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr ht), pow_succ, ← mul_assoc, map_mul,
      map_mul _ _ r]
    exact mul_le_mul' h le_rfl
  have hb (i) : a i ∈ O := by
    by_cases hi : i ≠ 0
    · exact ha _ hi
    push Not at hi
    subst i
    by_cases hn : p.coeff 0 = 0
    · simp [a, hn]
    rw [← Finset.add_sum_erase _ _ (mem_support_iff.mpr hn)] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem (sum_mem (fun _ h => ha _ (Finset.mem_erase.mp h).1))
  let b (i) : O := ⟨a i, hb i⟩
  have hb0 : ∑ i ∈ p.support, b i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h0
  have hb1 : ∑ i ∈ p.support, b i * (i : O) = 1 := by
    apply (show Function.Injective (algebraMap O K) from Subtype.val_injective)
    simp only [map_sum, map_mul, map_natCast, map_one]
    change ∑ i ∈ p.support, a i * (i : K) = 1
    unfold a
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_one_iff_eq ht]
    unfold t
    rw [derivative_eval, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases i with
    | zero => simp
    | succ i => rw [mul_right_comm _ (r ^ _), pow_succ, Nat.add_sub_cancel, ← mul_assoc _ _ r]
  have he : (∑ i ∈ p.support, b i • l (p.coeff i)) + l r = 0 := by
    conv_lhs =>
      rhs
      rw [← one_smul O (l r), ← hb1, Finset.sum_smul]
    rw [← Finset.sum_add_distrib, ← map_zero (hl.scaled t), ← hb0, map_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hei : (b i : K) * t = p.coeff i * r ^ i := div_mul_cancel₀ _ ht
    rw [hl.scaled_apply ht, hei, hl.mul (mem_support_iff.mp hi) (pow_ne_zero _ hr),
      hl.pow hr, smul_add, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [eq_neg_of_add_eq_zero_right he]
  exact S.neg_mem (sum_mem (fun _ _ => S.smul_mem _ (hs _)))

open IntermediateField

variable [IsAlgClosed K] {E : Type*} [Field E] [Algebra E K]
variable (hv : ∀ i : ℕ, O.valuation ((i : K) + 1) = 1)

omit hl [IsAlgClosed K] in
private lemma adjoin_alg {y z : K} (hy : IsAlgebraic E y) (hz : z ∈ E⟮y⟯) :
    IsAlgebraic E z := by
  have := isAlgebraic_adjoin_simple hy.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨z, hz⟩ : E⟮y⟯)).algHom E⟮y⟯.val

include hv

private lemma center_step (S : Submodule O M) (p : E[X]) (x : K)
    (hp : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0)
    (h : ∀ y : K, y = 0 ∨ aeval y (derivative p) = 0 → ∀ z ∈ E⟮y⟯, l z ∈ S) :
    l x ∈ S := by
  classical
  by_cases hx : x = 0
  · rw [hx, hl.zero]
    exact zero_mem _
  let q := (derivative p).map (algebraMap E K)
  have hq : q ≠ 0 := by
    unfold q
    exact fun e => hd (by rw [aeval_def, ← eval_map, e, eval_zero])
  let t := insert (0 : K) q.roots.toFinset
  have ht (y) : y ∈ t ↔ y = 0 ∨ aeval y (derivative p) = 0 := by
    rw [Finset.mem_insert, Multiset.mem_toFinset, mem_roots hq, aeval_def, ← eval_map]
    rfl
  obtain ⟨y, hy, hmin⟩ := t.exists_min_image (fun y => O.valuation (x - y)) (by simp [t])
  have hy' := (ht y).mp hy
  have hr : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hy'.elim hx hd)
  have hyb : O.valuation y ≤ O.valuation x := by
    have hm := hmin 0 ((ht _).mpr (.inl rfl))
    rw [sub_zero] at hm
    simpa only [sub_sub_cancel] using O.valuation.map_sub_le le_rfl hm
  specialize h _ hy'
  refine hl.mem_step S x y hyb (h _ (mem_adjoin_simple_self E y)) ?_
  let u := (p.map (algebraMap E K)).comp (X + C y)
  have hdu (z : K) : (derivative u).eval z = aeval (z + y) (derivative p) := by
    rw [derivative_comp, derivative_map, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  apply hl.implicit_step S hv u (x - y) hr
  · rwa [eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map, ← aeval_def]
  · rwa [hdu, sub_add_cancel]
  · intro z hz
    rw [hdu] at hz
    rw [sub_right_comm, sub_sub]
    exact hmin _ ((ht _).mpr (.inr hz))
  · intro i
    let w := (p.map (algebraMap E E⟮y⟯)).comp (X + C (AdjoinSimple.gen E y))
    have he : w.map (algebraMap E⟮y⟯ K) = u := by
      rw [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        Polynomial.map_add, map_X, map_C]
      rfl
    rw [← he, coeff_map]
    exact h _ (w.coeff i).property

variable [CharZero K]

private lemma mem_alg (S : Submodule O M)
    (hs : ∀ z, l (algebraMap E K z) ∈ S) {x : K} (hx : IsAlgebraic E x) :
    l x ∈ S := by
  have : CharZero E := CharZero.of_module K
  induction hn : (minpoly E x).natDegree using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hd := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval E x)
    refine hl.center_step hv S _ x (minpoly.aeval E x) hd ?_
    rintro y (rfl | hy) z hz
    · rw [adjoin_zero, IntermediateField.mem_bot] at hz
      obtain ⟨z, rfl⟩ := hz
      exact hs _
    have hd0 : derivative (minpoly E x) ≠ 0 := fun e => hd (by rw [e, map_zero])
    have hy' : IsAlgebraic E y := ⟨_, hd0, hy⟩
    have hz' := adjoin_alg hy' hz
    have := adjoin.finiteDimensional hy'.isIntegral
    refine ih _ ?_ hz' rfl
    calc
      (minpoly E z).natDegree ≤ (minpoly E y).natDegree := by
        rw [← adjoin.finrank hz'.isIntegral, ← adjoin.finrank hy'.isIntegral]
        exact finrank_le_of_le_right (adjoin_simple_le_iff.mpr hz)
      _ ≤ _ := natDegree_le_of_dvd (minpoly.dvd _ _ hy) hd0
      _ < _ := hn ▸ natDegree_derivative_lt (minpoly.natDegree_pos hx.isIntegral).ne'

omit hv [CharZero K] in
private lemma simple_aux (x : K) (U : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ U)
    (hy : ∀ y, IsAlgebraic E y → l (x - y) ∈ U) :
    Submodule.span O (l '' (E⟮x⟯ : Set K)) ≤ U := by
  have heval (p : E[X]) : l (aeval x p) ∈ U := by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map]
    refine hl.mem_mul (he _) (Multiset.prod_induction (fun z => l z ∈ U) _
      (fun _ _ => hl.mem_mul) (by rw [hl.one]; exact zero_mem _) ?_)
    intro _ hz
    obtain ⟨y, hr, rfl⟩ := Multiset.mem_map.mp hz
    rw [mem_roots', IsRoot, eval_map, ← aeval_def] at hr
    exact hy y ⟨p, fun e => hr.1 (by rw [e, Polynomial.map_zero]), hr.2⟩
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hz
  exact hl.mem_div (heval p) (heval q)

private lemma simple_rep (x : K) (S : Submodule O M)
    (he : ∀ z, l (algebraMap E K z) ∈ S)
    {m : M} (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K))) :
    ∃ w : K, m ∈ S ⊔ O ∙ l w := by
  let I := {y : K // IsAlgebraic E y}
  let y0 : I := ⟨0, isAlgebraic_zero⟩
  have : Nonempty I := ⟨y0⟩
  let T (y : I) := S ⊔ O ∙ l (x - y)
  have hle (y) : S ≤ T y := le_sup_left
  have ht (y : I) : l (x - y) ∈ T y :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : Directed (· ≤ ·) T := by
    have comp (y z : I) (h : O.valuation (x - y) ≤ O.valuation (x - z)) : T z ≤ T y := by
      refine sup_le (hle _) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
      refine hl.mem_step _ _ _ h (ht _) ?_
      rw [sub_sub_sub_cancel_left]
      exact hle _ (hl.mem_alg hv S he (y.property.sub z.property))
    intro y z
    rcases le_total (O.valuation (x - y)) (O.valuation (x - z)) with h|h
    · exact ⟨y, le_rfl, comp _ _ h⟩
    · exact ⟨z, comp _ _ h, le_rfl⟩
  have hu := hl.simple_aux x (iSup T)
    (fun z => le_iSup T y0 (hle y0 (he z)))
    (fun y hy => le_iSup T ⟨y, hy⟩ (ht _)) hm
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_of_directed T hd).mp hu
  exact ⟨_, hy⟩

variable {k : Type*} [Field k] [Algebra k K] [Algebra k E] [IsScalarTower k E K]

private lemma simple_eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (x : K) (m : M) (hm : m ∈ Submodule.span O (l '' (E⟮x⟯ : Set K)))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  have hs y : l (algebraMap E K y) ∈ S := Submodule.subset_span ⟨y, rfl⟩
  let V := Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))
  have hle : S ≤ (V.restrictScalars O).comap f := Submodule.span_le.mpr (by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨w, hw⟩ := hl.simple_rep hv x S hs hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine S.add_mem hy ?_
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact zero_mem _
  have hd := V.sub_mem he (show f y ∈ V from hle hy)
  have hc' : algebraMap O K c ≠ 0 := show (c : K) ≠ 0 by simpa using hc
  rw [map_add, add_sub_cancel_left, map_smul, hf, ← IsScalarTower.algebraMap_smul K,
    V.smul_mem_iff hc'] at hd
  exact S.smul_mem _ (hl.mem_alg hv S hs ((dlog_mem_span_iff K).mp hd))

/-- Elimination theorem: differential membership up to K-scaling
allows elimination retaining integrality and supplementary data. -/
theorem eliminate (f : M →ₗ[O] Ω[K⁄k]) (hf : ∀ x, f (l x) = dlog k x)
    (m : M) (hm : m ∈ Submodule.span O (Set.range l))
    (he : f m ∈ Submodule.span K (Set.range (fun y => dlog k (algebraMap E K y)))) :
    m ∈ Submodule.span O (Set.range (fun y => l (algebraMap E K y))) := by
  rw [← Set.image_univ] at hm
  obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hm
  let S := Submodule.span O (Set.range (fun y => l (algebraMap E K y)))
  refine induction_on_adjoin_finset t
    (fun F : IntermediateField E K => m ∈ Submodule.span O (l '' (F : Set K)) → m ∈ S)
    ?_ ?_ ?_
  · apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨y, rfl⟩
  · intro F x _ ih hx
    apply ih
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    have h := hl.simple_eliminate (E := F) hv f hf x m hx
      (Submodule.span_mono (by
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨_, F.algebraMap_mem y⟩, rfl⟩) he)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, rfl⟩
    exact ⟨_, y.property, rfl⟩
  · exact (Submodule.mem_span_image_iff_exists_fun O).mpr
      ⟨t, IntermediateField.subset_adjoin _ _, c, hc⟩

end IsLog
end OAI.NumberTheory.Vojta.Geometry.Dlog
