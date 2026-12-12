module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Extending valuations

* `exists_subring_with_center` supplies a valuation with a specified center.
* `ofSubring` represents a valuation ring as a log valuation
  surjecting onto its additive value group (with bottom element).
* `LogValuation.exists_extension` extends a log valuation, with divisible group,
  to an algebraic extension of fields (keeping the same target).
-/

public section

open OAI.RingTheory

variable {K L Γ Δ : Type*}
  [Field K] [Field L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

namespace OAI.RingTheory.LogValuation

section

open _root_.ValuationSubring

open IsLocalRing

/-- Existence of a valuation subring with prescribed center. -/
theorem exists_subring_with_center {A : Type*} [CommRing A] (f : A →+* K)
    (P : Ideal A) [P.IsPrime] (h : RingHom.ker f ≤ P) :
    ∃ S : ValuationSubring K, (∀ x, f x ∈ S) ∧ (∀ x, f x ∈ S.nonunits ↔ x ∈ P) := by
  have hu : ∀ y : P.primeCompl, IsUnit (f y) :=
    fun y => isUnit_iff_ne_zero.mpr fun hy => y.property (h (RingHom.mem_ker.mpr hy))
  let g : Localization.AtPrime P →+* K := IsLocalization.lift hu
  have hfg (x) : g (algebraMap A _ x) = f x := IsLocalization.lift_eq hu _
  obtain ⟨S, hg, hg'⟩ := exists_factor_valuationRing g
  let φ : Localization.AtPrime P →+* S := g.codRestrict S hg
  have hφ : IsLocalHom φ := hg'
  refine ⟨S, fun x => hfg x ▸ (hg _ : g _ ∈ S), fun x => ?_⟩
  rw [← hfg]
  change ((φ _ : S) : K) ∈ S.nonunits ↔ _
  rw [coe_mem_nonunits_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime P) P x]
  simp [mem_maximalIdeal]

/-- Extension of a valuation ring to an arbitrary field extension. -/
theorem exists_subring_extension (R : ValuationSubring K) (f : K →+* L) :
    ∃ S : ValuationSubring L, S.comap f = R := by
  obtain ⟨S, h, h'⟩ := exists_subring_with_center (f.comp R.subtype) (maximalIdeal R)
    (by
      have h : Function.Injective (f.comp R.subtype) := f.injective.comp R.subtype_injective
      rw [RingHom.injective_iff_ker_eq_bot] at h
      rw [h]; exact bot_le)
  refine ⟨S, ValuationSubring.ext _ _ fun x => ⟨fun hx => ?_, fun hR => h ⟨x, hR⟩⟩⟩
  by_contra hxR
  have hinv := R.inv_mem_nonunits_iff.mpr (Or.inr hxR)
  obtain ⟨hx', hx''⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hinv
  have hf : f x⁻¹ ∈ S.nonunits := (h' _).mpr hx''
  rw [map_inv₀, inv_mem_nonunits_iff] at hf
  have heq := f.injective ((hf.resolve_right (not_not.mpr hx)).trans (map_zero f).symm)
  exact hxR (heq ▸ R.zero_mem)

/-- Log valuation associated to a valuation ring, surjecting onto the
value group (with bottom). -/
noncomputable def ofSubring (S : ValuationSubring K) :
    LogValuation K (Additive S.ValueGroupˣ) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  LogValuation.ofValuation (S.valuation.map e.toMonoidWithZeroHom (OrderHomClass.monotone e))

theorem ofSubring_surjective (S : ValuationSubring K) :
    Function.Surjective (ofSubring S) :=
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  e.toEquiv.surjective.comp S.valuation_surjective

theorem ofSubring_le_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x ≤ 0 ↔ x ∈ S := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) ≤ 1 ↔ _
  rw [← map_one e, map_le_map_iff, S.valuation_le_one_iff]

theorem ofSubring_lt_zero_iff (S : ValuationSubring K) (x : K) :
    ofSubring S x < 0 ↔ x ∈ S.nonunits := by
  let e := (OrderMonoidIso.withZeroUnits (α := S.ValueGroup)).symm
  change e (S.valuation x) < 1 ↔ _
  rw [← map_one e, map_lt_map_iff]
  rfl

end

/-- If a finite sum drops in value, two terms tie at the maximum. -/
theorem exists_max_tie {A ι : Type*} [CommRing A] [LinearOrder ι]
    (v : LogValuation A Γ) {s : Finset ι} {f : ι → A}
    (h : ∃ k ∈ s, v (∑ i ∈ s, f i) < v (f k)) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ v (f i) = v (f j) ∧ ∀ k ∈ s, v (f k) ≤ v (f i) := by
  obtain ⟨k, hk, hlt⟩ := h
  obtain ⟨i, hi, hi'⟩ := s.exists_max_image (fun x => v (f x)) ⟨k, hk⟩
  have hni : ¬ ∀ j ∈ s, j ≠ i → v (f j) < v (f i) :=
    fun h => (hlt.trans_le (hi' k hk)).ne (v.map_sum_eq_of_lt hi h)
  push Not at hni
  obtain ⟨j, hj, hji, hj'⟩ := hni
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, hj, i, hi, h, le_antisymm (hi' _ hj) hj', fun _ hk => (hi' _ hk).trans hj'⟩
  · exact ⟨i, hi, j, hj, h, le_antisymm hj' (hi' _ hj), hi'⟩

open Polynomial

variable [Algebra K L]

/-- A root's value is commensurable with base values, with denominator at
most the degree. -/
theorem exists_nsmul_value_of_root (w : LogValuation L Δ) {p : K[X]} (hp : p ≠ 0)
    {x : L} (hx : x ≠ 0) (h : aeval x p = 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ p.natDegree ∧
      ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  rw [aeval_def, eval₂_eq_sum, sum_def] at h
  have hc {i} (hi : i ∈ p.support) : algebraMap K L (p.coeff i) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (mem_support_iff.mp hi)
  obtain ⟨i, hi, j, hj, hij, heq, -⟩ := w.exists_max_tie (s := p.support)
    (f := fun i => algebraMap K L (p.coeff i) * x ^ i) (by
      obtain ⟨k, hk⟩ := support_nonempty.mpr hp
      refine ⟨k, hk, ?_⟩
      rw [h, w.map_zero]
      exact bot_lt_iff_ne_bot.mpr (w.ne_bot (mul_ne_zero (hc hk) (pow_ne_zero _ hx))))
  have heq' := congrArg (·.unbotD 0) heq
  change w.value _ = w.value _ at heq'
  rw [w.value_mul (hc hi) (pow_ne_zero _ hx), w.value_mul (hc hj) (pow_ne_zero _ hx),
      w.value_pow, w.value_pow] at heq'
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le ..).trans (le_natDegree_of_mem_supp _ hj),
          p.coeff i / p.coeff j, div_ne_zero (mem_support_iff.mp hi) (mem_support_iff.mp hj), ?_⟩
  rw [map_div₀, w.value_div (hc hi) (hc hj), sub_nsmul _ hij.le, ← sub_eq_add_neg,
      sub_eq_sub_iff_add_eq_add]
  rw [add_comm, ← heq']

/-- In an algebraic extension, base values contain some positive multiple
of each value. -/
theorem exists_nsmul_value_of_isAlgebraic (w : LogValuation L Δ)
    {x : L} (h : IsAlgebraic K x) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : K, y ≠ 0 ∧ n • w.value x = w.value (algebraMap K L y) := by
  by_cases hx : x = 0
  · exact ⟨1, Nat.one_pos, 1, one_ne_zero, by simp [hx]⟩
  obtain ⟨p, hp, hp'⟩ := h
  obtain ⟨n, hn, -, hy⟩ := w.exists_nsmul_value_of_root hp hx hp'
  exact ⟨n, hn, hy⟩

variable [Module ℚ Γ]

/-- Two valuations with the same valuation ring: if the first values
(`w`) fill their target up to torsion and the second target is divisible,
there is an ordered embedding taking one to the other. -/
theorem exists_embedding_of_span (w : LogValuation K Δ) (v : LogValuation K Γ)
    (hsame : ∀ x, w x ≤ 0 ↔ v x ≤ 0)
    (hspan : ∀ a : Δ, ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x) :
    ∃ e : Δ →+o Γ, StrictMono e ∧ w.map e = v := by
  let R (a : Δ) (b : Γ) :=
    ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ n • a = w.value x ∧ n • b = v.value x
  have sub {a b c d} : R a b → R c d → R (a - c) (b - d) := by
    rintro ⟨m, hm, x, hx, hxw, hxv⟩ ⟨n, hn, y, hy, hyw, hyv⟩
    have hx' := pow_ne_zero n hx
    have hy' := pow_ne_zero m hy
    refine ⟨m * n, mul_pos hm hn, x ^ n / y ^ m, div_ne_zero hx' hy', ?_, ?_⟩
    · rw [w.value_div hx' hy', w.value_pow, w.value_pow, ← hxw, ← hyw,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
    · rw [v.value_div hx' hy', v.value_pow, v.value_pow, ← hxv, ← hyv,
          nsmul_sub, smul_smul, smul_smul, mul_comm n m]
  have le {a b c d} (hab : R a b) (hcd : R c d) : b ≤ d ↔ a ≤ c := by
    obtain ⟨n, hn, x, hx, hxw, hxv⟩ := sub hab hcd
    specialize hsame x
    rw [w.eq_value hx, v.eq_value hx, ← WithBot.coe_zero, ← WithBot.coe_zero,
        WithBot.coe_le_coe, WithBot.coe_le_coe, ← hxw, ← hxv] at hsame
    simpa only [nsmul_nonpos_iff hn.ne', sub_nonpos] using hsame.symm
  have uniq {a b c} (hab : R a b) (hac : R a c) : b = c :=
    le_antisymm ((le hab hac).mpr le_rfl) ((le hac hab).mpr le_rfl)
  have total (a) : ∃ b, R a b := by
    obtain ⟨n, hn, x, hx, hxw⟩ := hspan a
    exact ⟨(n : ℚ)⁻¹ • v.value x, n, hn, x, hx, hxw, by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]⟩
  choose f hf using total
  have hlt : StrictMono f := fun a b hab =>
    not_le.mp ((le (hf b) (hf a)).not.mpr (not_le.mpr hab))
  let e : Δ →+o Γ :=
    ⟨.ofMapSub f (fun x y => uniq (hf _) (sub (hf x) (hf y))), hlt.monotone⟩
  refine ⟨e, hlt, LogValuation.ext fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [map_apply, v.eq_value hx, w.eq_value hx, WithBot.map_coe, WithBot.coe_eq_coe]
  exact uniq (hf _) ⟨1, Nat.one_pos, x, hx, one_smul .., one_smul ..⟩

/-- Normalization of any extension valuation ring in an algebraic extension. -/
theorem exists_extension_of_ring (v : LogValuation K Γ) [Algebra.IsAlgebraic K L]
    (S : ValuationSubring L)
    (h : S.comap (algebraMap K L) = v.toValuation.valuationSubring) :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v ∧
      w.toValuation.valuationSubring = S := by
  obtain ⟨e, he, heq⟩ := ((ofSubring S).comap (algebraMap K L)).exists_embedding_of_span v
    (fun x => by
      rw [comap_apply, (ofSubring_le_zero_iff S), ← ValuationSubring.mem_comap, h]
      rfl)
    (fun a => by
      obtain ⟨x, hx⟩ := ofSubring_surjective S a
      rw [← (ofSubring S).value_eq hx]
      exact (ofSubring S).exists_nsmul_value_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x))
  refine ⟨(ofSubring S).map e, heq, ValuationSubring.ext _ _ fun x => ?_⟩
  change ((ofSubring S).map e) x ≤ 0 ↔ _
  rw [← ofSubring_le_zero_iff S]
  simpa only [map_apply, WithBot.map_zero, map_zero, WithBot.coe_zero] using
    (he.withBot_map.le_iff_le (a := ofSubring S x) (b := 0))

/-- Extension with the same value target in an algebraic extension. -/
theorem exists_extension (v : LogValuation K Γ) (L : Type*) [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ w : LogValuation L Γ, w.comap (algebraMap K L) = v := by
  obtain ⟨S, hS⟩ := exists_subring_extension v.toValuation.valuationSubring (algebraMap K L)
  obtain ⟨w, hw, -⟩ := v.exists_extension_of_ring S hS
  exact ⟨w, hw⟩

end OAI.RingTheory.LogValuation
