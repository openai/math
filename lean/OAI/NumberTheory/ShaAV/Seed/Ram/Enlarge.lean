module

public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.ShaAV.Bridge.Cycl
import Mathlib.RingTheory.RootsOfUnity.Complex

public section
noncomputable section

namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Real Module IntermediateField

attribute [local instance] pads

/-- At least N distinct residues over q at every embedding. -/
@[expose] def ResidueWide (L : Amb) (q : Nat.Primes) (N : ℕ) : Prop :=
  ∀ e : Pad q, ∃ t : Fin N → ℂ, (∀ i, t i ∈ L ∧ ‖e (t i)‖ ≤ 1) ∧
    ∀ i j, i ≠ j → ‖e (t i - t j)‖ = 1

lemma ResidueWide.mono {K L : Amb} {q : Nat.Primes} {M N : ℕ} (h : ResidueWide K q N)
    (hKL : K ≤ L) (hMN : M ≤ N) : ResidueWide L q M := by
  intro e
  obtain ⟨t, ht, ht'⟩ := h e
  exact ⟨t ∘ Fin.castLE hMN, fun i => ⟨hKL (ht _).1, (ht _).2⟩,
    fun i j hij => ht' _ _ (fun he => hij (Fin.ext (congrArg (@Fin.val N) he)))⟩

private theorem enlarge_at (F : Amb) [NumberField F] (l : Nat.Primes) {N : ℕ} (hN : 0 < N) :
    ∃ (L : Amb) (_ : NumberField L), F ≤ L ∧
      log (finrank ℚ L) ≤ log N + log l.val + log (finrank ℚ F) ∧
      rdLog L ≤ rdLog F + (log N + 2 * log l.val) ∧
      ∀ q : Nat.Primes, q ≠ l →
        (∀ e : Pad q, localDiff L e = localDiff F e) ∧ ResidueWide L q N := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hN l.property.one_lt
  let m := l.val ^ (k + 1)
  have hmN : N < m := hk'
  have hm := (lt_trans hN hmN).ne'
  have hml : log m ≤ log N + log l.val := by
    rw [← log_mul (Nat.cast_pos.mpr hN).ne' (Nat.cast_pos.mpr l.property.pos).ne', ← Nat.cast_mul]
    apply log_le_log (Nat.cast_pos.mpr (lt_trans hN hmN))
    exact Nat.cast_le.mpr ((pow_succ ..).trans_le (Nat.mul_le_mul_right _ hk))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm
  let K := ℚ⟮ζ⟯
  let L := K ⊔ F
  have hmζ := Polynomial.monic_X_pow_sub_C (1 : ℚ) hm
  have haζ : Polynomial.aeval ζ ((Polynomial.X : Polynomial ℚ) ^ m - Polynomial.C 1) = 0 := by
    simp [hζ.pow_eq_one]
  have hi : IsIntegral ℚ ζ := ⟨_, hmζ, haζ⟩
  haveI : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  haveI : NumberField K := NumberField.of_module_finite ℚ _
  have hd : finrank ℚ L ≤ m * finrank ℚ F := by
    refine (K.finrank_sup_le F).trans (Nat.mul_le_mul_right _ ?_)
    rw [show finrank ℚ K = _ from adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min _ _ hmζ haζ)).trans_eq
      Polynomial.natDegree_X_pow_sub_C
  have hFL : F ≤ L := le_sup_right
  have hq {q : Nat.Primes} (hq : q ≠ l) : ¬ q.val ∣ m := fun h => hq (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp (q.property.dvd_of_dvd_pow h)))
  have hdq {q : Nat.Primes} (hne : q ≠ l) (e : Pad q) : localDiff L e = localDiff F e := by
    refine le_antisymm (Pads.localDiff_le ?_) (Pads.localDiff_mono hFL e)
    intro g hg hgF
    refine Fixes.sup (fixes_adjoin.mpr ?_) hgF
    rintro x (rfl : x = ζ)
    apply hg
    exact (show _ ≤ ur e from le_sup_right)
      (subset_adjoin ℚ _ ⟨m, hq hne, hζ.pow_eq_one⟩)
  refine ⟨L, inferInstance, hFL, ?_, ?_, ?_⟩
  · have := log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hd)
    rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hm)
      (Nat.cast_pos.mpr finrank_pos).ne'] at this
    exact this.trans (by gcongr)
  · rw [← Finset.sum_singleton (f := fun _ => log N + 2 * log l.val) l]
    refine Pads.rdLog_le {_} _ ?_ (fun q h e => (hdq (by simpa using h) e).le)
    intro q h e
    obtain rfl := Finset.mem_singleton.mp h
    exact (Pads.localDiff_extension e hFL hd).trans (by linarith only [hml])
  · intro q hne
    refine ⟨hdq hne, fun e => ?_⟩
    have he : IsPrimitiveRoot (e ζ) m := hζ.map_of_injective e.injective
    let z : cpInt q := ⟨e ζ, (prim_norm hm he).le⟩
    have ho := (residue_primitive z (hq hne) he).eq_orderOf
    refine ⟨fun i => ζ ^ i.val, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
    · exact (show K ≤ L from le_sup_left) (K.pow_mem (mem_adjoin_simple_self ℚ ζ) i.val)
    · rw [map_pow, norm_pow, prim_norm hm he, one_pow]
    · rw [map_sub, map_pow, map_pow]
      exact residue_pow_sep z ((i.isLt.trans hmN).trans_eq ho) ((j.isLt.trans hmN).trans_eq ho)
        (fun he => hij (Fin.ext he))

/-- Uniform residue field enlargement. Only `F` and `S` enter the cost constant;
`N` and `p` are arbitrary and no splitting hypothesis is needed. -/
theorem enlargeResidue (F : Amb) [NumberField F] (S : Finset Nat.Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ p : Nat.Primes,
      ∃ (L : Amb) (_ : NumberField L), F ≤ L ∧
        log (finrank ℚ L) ≤ C * (1 + log N) ∧
        adelicCost L ≤ C * (1 + log N) ^ 2 ∧
        ∀ q ∈ insert p S,
          (∀ e : Pad q, localDiff L e = localDiff F e) ∧ ResidueWide L q N := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset S
  obtain ⟨l', hl'⟩ := Infinite.exists_notMem_finset (insert l S)
  let b := max (log l.val) (log l'.val)
  have hb : 0 ≤ b := (log_nonneg (Nat.one_le_cast.mpr l.property.pos)).trans (le_max_left ..)
  have hd : 0 ≤ log (finrank ℚ F) := log_nonneg (Nat.one_le_cast.mpr finrank_pos)
  let a := 1 + log (finrank ℚ F) + |rdLog F| + 2 * b
  have ha : 1 ≤ a := by unfold a; linarith [abs_nonneg (rdLog F)]
  refine ⟨100 * a ^ 2 + a, by linarith [sq_nonneg a], fun N hN p => ?_⟩
  obtain ⟨r, hr, hr'⟩ : ∃ r ∉ insert p S, log r.val ≤ b := by
    by_cases h : l = p
    · subst p; exact ⟨l', hl', le_max_right ..⟩
    · exact ⟨l, by simpa [h], le_max_left ..⟩
  obtain ⟨L, _, hFL, hdeg, hrd, hq⟩ := enlarge_at F r hN
  have hy : 0 ≤ log N := log_nonneg (Nat.one_le_cast.mpr hN)
  have h1 : a + log N ≤ a * (1 + log N) := by nlinarith only [ha, hy]
  have hd' : 1 + log (finrank ℚ L) ≤ a * (1 + log N) := by
    refine le_trans ?_ h1
    dsimp only [a]; linarith only [hr', hb, hdeg, abs_nonneg (rdLog F)]
  have hr' : rdLog L ≤ a * (1 + log N) ^ 2 := by
    calc
      _ ≤ a + log N := by
        dsimp only [a]; linarith only [hrd, hr', hd, le_abs_self (rdLog F)]
      _ ≤ a * (1 + log N) := h1
      _ ≤ _ := by gcongr; nlinarith only [hy]
  have hdL : 0 ≤ log (finrank ℚ L) := log_nonneg (Nat.one_le_cast.mpr finrank_pos)
  refine ⟨L, inferInstance, hFL, ?_, ?_, fun q hq' => hq q (by rintro rfl; contradiction)⟩
  · refine (show log (finrank ℚ L) ≤ a * (1 + log N) by linarith only [hd']).trans ?_
    gcongr; linarith only [sq_nonneg a]
  · rw [adelicCost, add_mul, mul_assoc, ← mul_pow]
    gcongr

end SAV
