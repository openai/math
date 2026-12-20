module

public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

private lemma square_near (L : Type)
    [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] :
    ∀ᶠ x : L in 𝓝 1, ∃ y, y ^ 2 = x := by
  have h := (hasStrictDerivAt_pow 2 (1 : L)).map_nhds_eq (by simp)
  rw [one_pow] at h
  rw [← h]
  exact eventually_map.mpr (Eventually.of_forall fun x ↦ ⟨x, rfl⟩)

private lemma radicand (S : Finset Nat.Primes) :
    ∃ d : ℤ, d < 0 ∧ ∀ p ∈ S, ∃ y : Ground (some p), y ^ 2 = d := by
  let n := 2 * ∏ p ∈ S, p.val
  have zn : 1 < n := by
    have : 0 < ∏ p ∈ S, p.val := Finset.prod_pos (fun p _ => p.property.pos)
    unfold n
    omega
  let d (k : ℕ) : ℤ := 1 - (n : ℤ)^k
  have e : ∀ᶠ k in atTop, ∀ p ∈ S, ∃ y : Ground (some p), y ^ 2 = d k := by
    refine (eventually_all_finset S).mpr fun p hp ↦ ?_
    have t : Tendsto (fun k ↦ (d k : ℚ_[p.val])) atTop (𝓝 1) := by
      simp only [d, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast]
      have hlt : ‖(n : ℚ_[p.val])‖ < 1 :=
        Padic.norm_natCast_lt_one_iff.mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_sub 1
    exact t.eventually (square_near _)
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop 0).and e).exists
  exact ⟨_, sub_neg.mpr (one_lt_pow₀ (by exact_mod_cast zn) hk.ne'), h⟩

variable {K : Type} [Field K] [NumberField K] {d : ℤ}

private lemma fixed_spot {r : Row} {y : Ground r}
    (hy : y ^ 2 = d)
    (σ : K →+* K) (x : K) (hx : x ^ 2 = d)
    (w : Spot K r) (hw : w.under σ = w) :
    σ x = x := by
  obtain ⟨a, rfl⟩ := Spot.of_surjective w
  rw [Spot.under_of] at hw
  obtain ⟨g, h⟩ := Spot.of_eq.mp hw.symm
  apply a.injective
  apply (liftAir r).injective
  change liftAir r ((a.comp σ) x) = _
  rw [← h, Emb.smul_apply, lift_airLoc]
  have e : liftAir r (a x) ^ 2 = (algebraMap _ _ y : Air r)^2 := by
    rw [← map_pow, ← map_pow, hx, ← map_pow, hy]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e <;> rw [e] <;> simp

private lemma no_root (hc : ¬AllComplex K) (hd : d < 0) (x : K) :
    x ^ 2 ≠ d := by
  intro h
  apply hc
  intro v
  rcases v.arch_cases with e|e
  · have j := congrArg ((v.real e).toRingHom.comp v.diag) h
    rw [map_pow, map_intCast] at j
    exact ((sq_nonneg _).not_gt (j.trans_lt (by exact_mod_cast hd))).elim
  · exact e

private lemma double_raw (hc : ¬ AllComplex K) (S : Finset Nat.Primes) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M)
      (i : K →+* M) (σ : M ≃+* M),
      AllComplex M ∧ orderOf σ = 2 ∧
      (∀ x, σ x = x ↔ ∃ y, i y = x) ∧
      ∀ p ∈ S, ∀ w : Spot M (some p), w.under σ.toRingHom ≠ w := by
  obtain ⟨d, hd, root⟩ := radicand S
  have : Fact (∀ x : K, x ^ 2 ≠ d + 0 * x) := ⟨by simpa using no_root hc hd⟩
  let M := QuadraticAlgebra K (d : K) 0
  let := NumberField.of_module_finite K M
  let x : M := ⟨0, 1⟩
  let σ : M ≃+* M :=
    RingEquiv.ofBijective (starRingEnd M) star_involutive.bijective
  have sq : x ^ 2 = d := by ext <;> simp [x, M, pow_two]
  have ns : σ x ≠ x := by
    change star x ≠ x
    intro e
    have ei : (-1 : K) = 1 := congrArg QuadraticAlgebra.im e
    norm_num at ei
  refine ⟨M, inferInstance, inferInstance, algebraMap K M, σ, ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact no_root h hd x sq
  · refine orderOf_eq_prime ?_ ?_
    · rw [pow_two]
      exact RingEquiv.ext star_involutive
    · intro e
      rw [e] at ns
      exact ns rfl

  · intro z
    change star z = _ ↔ _
    constructor
    · intro e
      have : -z.im = z.im := congrArg QuadraticAlgebra.im e
      exact ⟨z.re, QuadraticAlgebra.ext rfl (neg_eq_self.mp this).symm⟩
    · rintro ⟨y, rfl⟩
      ext <;> simp [M]
  · intro p hp w e
    obtain ⟨y, hy⟩ := root p hp
    exact ns (fixed_spot hy _ x sq w e)

lemma double (hc : ¬ AllComplex K) (S : Finset Nat.Primes) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M)
      (t : Flight K M),
      AllComplex M ∧ ∀ p ∈ S, ∀ v : Spot K (some p), t.Split v := by
  obtain ⟨M, _, _, i, g, c, o, f, s⟩ := double_raw hc S
  refine ⟨M, _, _, ⟨2, Nat.prime_two, i, g, o, f⟩, c, fun p hp v ↦ ?_⟩
  obtain ⟨w, h⟩ := Spot.under_surjective i v
  exact ⟨w, h, s p hp w⟩
