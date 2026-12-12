module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.Interpolation
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import all OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Unbounded.Switch.AdjoinCoordinate
import OAI.NumberTheory.Vojta.Unbounded.Switch.CoordinateChanges
import all OAI.NumberTheory.Vojta.Unbounded.Switch.ElementaryInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.CriticalValues

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Polynomial
open Function (update)

variable {I K : Type} [Field K]

/-- After some lower-level moves it suffices to profit in a single slot
with other slots integral. -/
private lemma Link.gain [Fintype I] [CharZero K] [DecidableEq I]
    {O : ValuationSubring K} {m n : ℕ} {y z : I → K} {d Δ : K}
    (h : Link m y z d) (hm : m < n) (hy : AlgebraicIndependent ℚ y)
    (i : I) (c : ℚ) (hint : ∀ j, j ≠ i → z j ∈ O)
    (hlt : O.valuation (z i - c) < O.valuation (Δ * d)) :
    ∃ j ∈ helpers n y, 1 < O.valuation (Δ * j) := by
  obtain ⟨j, ⟨l, hl, hl'⟩, hj⟩ := ElementaryInterpolation.paid_of_shifts O.valuation z (h.ai hy)
    (fun k => if k = i then Δ * d else 1) (Δ * d) (by simp)
    (fun k => if k = i then c else 0) (fun k => by
      split
      · subst k; exact hlt.le
      · simpa [O.valuation_le_one_iff] using hint k ‹_›)
    ⟨i, by simpa using hlt⟩
  obtain ⟨k, hk, hg⟩ := h.gen hl
  refine ⟨_, ⟨_, hg, fun e he => ?_⟩, by rwa [← mul_assoc]⟩
  rcases Multiset.mem_add.mp he with he | he
  · exact (hk e he).trans_lt hm
  · exact (hl' e he).trans_le (Nat.zero_lt_of_lt hm)

namespace MonicStep

private def mix (r x y : K) := x + r * (y - x)

private lemma mul_mix (a b s x y : K) (hb : b ≠ 0) :
    s * b * mix (a / b) x y = s * (b * x + a * (y - x)) := by
  rw [mix, mul_assoc, mul_add b, ← mul_assoc b, mul_div_cancel₀ _ hb]

-- Early normalization: clear the parameter denominator B in the
-- interpolation polynomial, giving f with leading coefficient a.
-- Integral normalization then produces q; differentiate its defining
-- identity composed with aX.
private lemma normal_form {R : Type} [CommRing R] [Algebra R K] {p : R[X]}
    (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (a b : R) (ha : a ≠ 0) (hb : algebraMap R K b ≠ 0) (x : K) :
    let A := algebraMap R K a
    let B := algebraMap R K b
    let s := A ^ (p.natDegree - 1) * B
    ∃ q : R[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      aeval (A * x) q = s * mix (A / B) x (aeval x p) ∧
      A * aeval (A * x) q.derivative = s * mix (A / B) 1 (aeval x p.derivative) := by
  let f := C b * X + C a * (p - X)
  have hc : f.coeff p.natDegree = a := by
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_sub, hm.coeff_natDegree,
      coeff_X, ite_eq_right (by omega), sub_zero, mul_one, mul_zero, zero_add]
  have hfd : f.natDegree = p.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (hc.trans_ne ha)
    unfold f
    compute_degree!
    omega
  have hl : f.leadingCoeff = a := by rw [leadingCoeff, hfd, hc]
  have he : f.integralNormalization.comp (C a * X) = C (a ^ (p.natDegree - 1)) * f := by
    have h := integralNormalization_eval₂_leadingCoeff_mul
      (show 1 ≤ f.natDegree by omega) C X
    rwa [hl, hfd, eval₂_C_X, ← map_pow] at h
  have hne : f ≠ 0 := leadingCoeff_ne_zero.mp (hl.trans_ne ha)
  refine ⟨_, monic_integralNormalization hne, natDegree_integralNormalization.trans hfd, ?_⟩
  rw [mul_mix _ _ _ _ _ hb, mul_mix _ _ _ _ _ hb]
  simpa only [f, derivative_comp, derivative_C_mul, derivative_X, aeval_comp, aeval_C, aeval_X,
    map_mul, map_add, map_sub, map_one, map_pow (algebraMap R K), mul_one] using
    And.intro (congrArg (aeval x) he) (congrArg (aeval x) (congrArg derivative he))

variable [DecidableEq I] {x : I → K} {i j : I} {O : ValuationSubring K}

-- Either t is near the pole parameter, or B, A are units and Δ is small.
private lemma split (i : I) (k n : ℕ) {t p d : K} (ht : t ∈ O)
    (hx : ∀ h, x h ∈ O) (hp : p ∈ O) (hd : d ∈ O)
    (htwo : O.valuation (2 : K) = 1) :
    let A := t ^ k
    let B := (t - 2) ^ 2
    let r := A / B
    let Δ := mix r 1 d
    (O.valuation Δ ≠ 1 ∨ ∃ h, update x i (mix r (x i) p) h ∉ O) →
      O.valuation A = 1 ∧
        (O.valuation (t - 2) < 1 ∨ O.valuation (Δ * (A ^ n * B)) < 1) := by
  intro A B r Δ hnew
  have h : O.valuation (t - 2) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (sub_mem ht (ofNat_mem _ _))
  rcases h.lt_or_eq with h | h
  · have ht' := O.valuation.map_add_eq_of_lt_right (h.trans_eq htwo.symm)
    rw [sub_add_cancel, htwo] at ht'
    exact ⟨by rw [map_pow, ht', one_pow], .inl h⟩
  have hb : O.valuation B = 1 := by rw [map_pow, h, one_pow]
  have hr : O.valuation r = O.valuation A := by rw [map_div₀, hb, div_one]
  have ha : O.valuation A ≤ 1 := (O.valuation_le_one_iff _).mpr (pow_mem ht _)
  have hm {a b} (a' : a ∈ O) (b' : b ∈ O) : mix r a b ∈ O :=
    add_mem a' (mul_mem ((O.valuation_le_one_iff _).mp (hr.trans_le ha)) (sub_mem b' a'))
  have hy := (Function.forall_update_iff (a := i) x (fun _ z => z ∈ O)).mpr
    ⟨hm (hx i) hp, fun _ _ => hx _⟩
  have hne := hnew.resolve_right (not_exists_of_forall_not fun h => not_not.mpr (hy h))
  have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hm (one_mem _) hd)) hne
  have ha' : O.valuation A = 1 := by
    refine ha.eq_or_lt.resolve_right fun hs => hne ?_
    unfold Δ mix
    rw [O.valuation.map_add_eq_of_lt_left, map_one]
    rw [map_mul, hr, map_one]
    have hsub := (O.valuation_le_one_iff _).mpr (sub_mem hd (one_mem _))
    exact (mul_le_of_le_one_right' hsub).trans_lt hs
  refine ⟨ha', .inr ?_⟩
  rwa [map_mul, map_mul, map_pow, ha', hb, one_pow, mul_one, mul_one]

variable [CharZero K]

-- For scaling the interpolated output by s (a product of split linear factors).
private lemma link_scale (hx : AlgebraicIndependent ℚ x) (hij : i ≠ j) (n : ℕ) :
    let s := x j ^ n * (x j - 2) ^ 2
    Link 1 x (update x i (s * x i)) s := by
  simp only
  induction n with
  | zero =>
    have h := link_mul_sub hij 2 hx
    simpa only [Function.update_self, Function.update_of_ne hij.symm, Function.update_idem,
      Rat.cast_ofNat, pow_zero, one_mul, sq, mul_assoc, mul_comm (x i)] using
      h.trans (link_mul_sub hij 2 (h.ai hx))
  | succ n ih =>
    have h := ih.trans (link_mul (ih.ai hx) hij)
    simpa only [Function.update_self, Function.update_of_ne hij.symm, Function.update_idem,
      pow_succ', mul_comm _ (x j), mul_assoc] using h

variable [Fintype I]

-- When the normalized derivative is small, apply Critical.exists_monic_lower_degree to q.
-- After the level-one path (output scaling with factor s), our i-th
-- coordinate is q(u) and |Δ s| = |q'(u)|. Continue with the monic g
-- given by that lemma; the winning final shifts can all be zero since
-- |g(q(u))| < |Δ s g'(q(u))| and the other slots are integral.
private lemma critical {q : Polynomial (others x i)} {n : ℕ}
    (hm : q.Monic) (hd : 2 ≤ n) (hn : q.natDegree = n)
    {y : I → K} {Δ s u : K} (hy : AlgebraicIndependent ℚ y)
    (hv : ∀ k : ℕ, O.valuation ((k : K) + 1) = 1) (hx : ∀ h, x h ∈ O)
    (h : Link 1 y (update x i (aeval u q)) s)
    (he : O.valuation (Δ * s) = O.valuation (aeval u q.derivative))
    (hnz : Δ ≠ 0) (hs : O.valuation (Δ * s) < 1) :
    ∃ j ∈ helpers n y, 1 < O.valuation (Δ * j) := by
  subst n
  have hqnz : aeval u q.derivative ≠ 0 := by
    rw [← O.valuation.pos_iff, ← he, O.valuation.pos_iff]
    exact mul_ne_zero hnz (h.ne_zero hy)
  obtain ⟨g, hg, hgpos, hgdeg, hglt⟩ := Critical.exists_monic_lower_degree hv hm hd hqnz (he ▸ hs)
  have h' := link_monic (h.ai hy) i _ (hg.map (algebraMap (others x i) K))
    (by rwa [hg.natDegree_map]) (fun k => by
      rw [others_update, coeff_map]
      exact (g.coeff k).property)
  rw [hg.natDegree_map, derivative_map, Function.update_self, eval_map_algebraMap,
    eval_map_algebraMap, Function.update_idem] at h'
  apply ((h.mono hgpos).trans h').gain hgdeg hy i 0
    (fun k hk => by rw [Function.update_of_ne hk]; exact hx _)
  rwa [Function.update_self, Rat.cast_zero, sub_zero, ← mul_assoc, map_mul, he, mul_comm, ← map_mul]

omit [DecidableEq I] [Fintype I] in
private lemma integral_eval (hv : ∀ c, algebraMap ℚ K c ∈ O)
    (hx : ∀ h, x h ∈ O) (p : Polynomial (others x i)) {z : K} (hz : z ∈ O) :
    aeval z p ∈ O := by
  have h : others x i ≤ ⟨O.toSubsemiring, hv⟩ := Algebra.adjoin_le (by
    rintro _ ⟨k, -, rfl⟩
    exact hx k)
  let S : Subalgebra (others x i) K := ⟨O.toSubsemiring, fun c => h c.property⟩
  exact Algebra.adjoin_singleton_le (S := S) hz (aeval_mem_adjoin_singleton _ z)

-- The appended parameter here is x j. Produce a helper at an arbitrary
-- new valuation (the disjunction in Pays).
private lemma payment (hij : i ≠ j) (k : ℕ) {p : Polynomial (others x i)}
    (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hv : ∀ c, algebraMap ℚ K c ∈ O)
    (hx : ∀ h, x h ∈ O) :
    let A := x j ^ k
    let B := (x j - 2) ^ 2
    let r := A / B
    let y := update x i (mix r (x i) (aeval (x i) p))
    let Δ := mix r 1 (aeval (x i) p.derivative)
    AlgebraicIndependent ℚ y → Δ ≠ 0 →
      (O.valuation Δ ≠ 1 ∨ ∃ h, y h ∉ O) →
      ∃ z ∈ helpers p.natDegree y, 1 < O.valuation (Δ * z) := by
  intro A B r y Δ hy hnz hnew
  have hv' := OAI.NumberTheory.Vojta.Geometry.Dlog.val_nat O hv
  let s := A ^ (p.natDegree - 1) * B
  obtain ⟨ha, hor⟩ : O.valuation A = 1 ∧
      (O.valuation (x j - 2) < 1 ∨ O.valuation (Δ * s) < 1) :=
    split i k _ (hx _) hx (integral_eval hv hx p (hx _)) (integral_eval hv hx _ (hx _))
      (by simpa [one_add_one_eq_two] using hv' 1) hnew
  have hj : y j = x j := Function.update_of_ne hij.symm _ _
  have hA : A ≠ 0 := (_root_.map_ne_zero _).mp (ha.trans_ne one_ne_zero)
  have hB : B ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by simpa [hj] using ne_rat hy j 2))
  -- Normalize.
  have ht := mem_others x hij.symm
  let a : others x i := ⟨A, pow_mem ht _⟩
  let b : others x i := ⟨B, pow_mem (sub_mem ht (ofNat_mem _ _)) _⟩
  let u := A * x i
  obtain ⟨q, hq, hqd, he, he'⟩ := normal_form hm hd a b (Subtype.coe_ne_coe.mp hA) hB (x i)
  change aeval u q = s * mix r (x i) (aeval (x i) p) at he
  change A * aeval u q.derivative = s * Δ at he'
  have hlink : Link 1 y (update x i (aeval u q)) s := by
    have := link_scale hy hij (k * (p.natDegree - 1))
    simp only [hj, pow_mul] at this
    rw [he]
    simpa only [y, Function.update_self, Function.update_idem] using this
  by_cases hs : O.valuation (Δ * s) < 1
  · exact critical hq hd hqd hy hv' hx hlink
      (by rw [mul_comm, ← he', map_mul, ha, one_mul]) hnz hs
  · -- Otherwise t-2 lies in the maximal ideal. So we can just profit in
    -- the parameter slot since after scaling all coordinates are integral.
    have hu : u ∈ O := mul_mem (pow_mem (hx _) _) (hx _)
    have hint := (Function.forall_update_iff (a := i) x (fun _ z => z ∈ O)).mpr
      ⟨integral_eval hv hx q hu, fun _ _ => hx _⟩
    apply hlink.gain hd hy j 2 (fun k _ => hint k)
    rw [Rat.cast_ofNat, Function.update_of_ne hij.symm]
    exact (hor.resolve_right hs).trans_le (not_lt.mp hs)

private lemma endpoints (a : Bool) :
    ∃ k : ℕ, ∀ x y : K,
      Endpoints a (fun t => mix (t ^ k / (t - 2) ^ 2) x y) x y := by
  let k := if a then 2 else 1
  have hk : k ≠ 0 := by unfold k; split <;> decide
  let r (t : K) := t ^ k / (t - 2) ^ 2
  have here (t) (ht : (t - 2) ^ 2 ≠ 0) : Specializes (some t) r (r t) :=
    ((Specializes.id t).pow k).div (((Specializes.id t).sub (.const 2)).pow 2) ht
  have h₀ : Specializes (some 0) r 0 := by
    simpa [r, hk] using here 0 (by norm_num)
  have h₁ : Specializes (some 1) r 1 := by
    simpa [r, show (1 : K) - 2 = -1 by ring] using here 1 (by norm_num)
  have hn : Specializes none r (if a then 1 else 0) := by
    have h : Specializes none (fun t : K => t ^ 2 / (t - 2) ^ 2) 1 := by
      simpa [ElementaryInterpolation.ratio, div_pow] using
        (ElementaryInterpolation.ratio_infty (K := K) 0 2).pow 2
    cases a
    · simpa [r, k, div_mul_eq_mul_div, sq] using h.mul Specializes.recip
    · exact h
  refine ⟨k, fun x y => ?_⟩
  have hm {z b} (h : Specializes z r b) :
      Specializes z (fun t => mix (r t) x y) (mix b x y) :=
    (Specializes.const _).add (h.mul (.const _))
  refine ⟨?_, ?_, ?_⟩
  · simpa [mix] using hm h₀
  · simpa [mix] using hm h₁
  · cases a <;> simpa [mix] using hm hn

end MonicStep

open MonicStep

/-- Interpolation requirement for a monic move of degree at least two. -/
public theorem interpolation_monic [CharZero K] [DecidableEq I] [Fintype I]
    {x : I → K} (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
    (hc : ∀ n, p.coeff n ∈ others x i) :
    Interpolation x (update x i (p.eval (x i))) (p.derivative.eval (x i)) p.natDegree := by
  intro a
  obtain ⟨k, hk⟩ := endpoints (K := K) a
  let r (t : K) := t ^ k / (t - 2) ^ 2
  refine ⟨fun t => update x i (mix (r t) (x i) (p.eval (x i))), _, ?_, hk ..,
    Filter.Eventually.of_forall fun t _ => ?_⟩
  · intro j
    by_cases h : j = i
    · simp only [h, Function.update_self]
      exact hk ..
    · simpa [h, mix] using hk (x j) (x j)
  · -- Apply payment with p restricted to an appropriate coefficient ring.
    let S := others (extend x t) (some i)
    obtain ⟨q, he⟩ : ∃ q : Polynomial S, q.map (algebraMap S K) = p :=
      (mem_map_range (algebraMap S K)).mpr fun n =>
        ⟨⟨_, others_le_extend x i t (hc n)⟩, rfl⟩
    subst p
    have hq := monic_of_injective (f := algebraMap S K) Subtype.val_injective hm
    rw [hq.natDegree_map] at hd
    rw [extend_update, derivative_map, eval_map_algebraMap, eval_map_algebraMap, hq.natDegree_map]
    intro hy hnz O hv hx ht
    exact payment (j := none) (by simp) k hq hd hv (fun
      | some j => hx j
      | none => ht) hy hnz

end OAI.NumberTheory.Vojta.Unbounded.Switch
