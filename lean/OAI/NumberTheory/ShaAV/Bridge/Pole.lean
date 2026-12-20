module
public import OAI.NumberTheory.ShaAV.Bridge.Avoid
public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits IntermediateField

/-- More than n residue classes are represented. -/
def LargeResidue (K : Amb) {q} (e : Pad q) (n : ℕ) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ n < S.ncard ∧ (∀ x ∈ S, x ∈ K ∧ ‖e x‖ ≤ 1) ∧
    S.Pairwise (fun x y => ‖e (x-y)‖ = 1)

lemma largeResidue {K : Amb} {q : Nat.Primes} (e : Pad q) (n : ℕ)
    {ζ : ℂ} (hK : ζ ∈ K) (h : ‖e ζ‖ ≤ 1)
    (ho : n < orderOf (cpRed q ⟨e ζ, h⟩)) : LargeResidue K e n := by
  let f (i : Fin (n+1)) := ζ ^ i.val
  have sep (i j : Fin (n+1)) (hne : i ≠ j) : ‖e (f i - f j)‖ = 1 := by
    unfold f
    rw [map_sub, map_pow, map_pow]
    exact residue_pow_sep ⟨e ζ, h⟩ (by omega : i.val < _) (by omega : j.val < _)
      (fun he => hne (Fin.ext he))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra hne
    simpa [eq] using sep i j hne
  refine ⟨Set.range f, Set.finite_range f, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective inj]
    simp
  · rintro _ ⟨i, rfl⟩
    refine ⟨K.pow_mem hK i.val, ?_⟩
    unfold f
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact sep i j (fun he => hne (congrArg f he))

private lemma fresh (T : Finset Nat.Primes) : ∃ p : Nat.Primes, p ∉ T :=
  Infinite.exists_notMem_finset T

private lemma calm_root {ζ : ℂ} {N : ℕ} (h : ζ ^ N = 1)
    (L : Amb) [NumberField L] [IsGalois ℚ L] [NumberField ℚ⟮ζ⟯]
    {q : Nat.Primes} (hq : ¬ q.val ∣ N) :
    Spec.Calm L (hull (L ⊔ ℚ⟮ζ⟯)) q := by
  refine ⟨le_sup_left.trans (le_hull _), fun e g hg hf => ?_⟩
  rw [Spec.fixes_hull_iff]
  intro z
  rw [fixes_sup, Spec.fixes_conj, fixes_adjoin]
  refine ⟨fun _ hx => hf _ (map_mem_galois L z hx), ?_⟩
  rintro x (rfl : x = ζ)
  exact z.symm_apply_eq.mpr (hg (z x) ((le_sup_right : _ ≤ ur e) (subset_adjoin _ _
    ⟨N, hq, by rw [← map_pow, h, map_one]⟩)))

variable {ι : Type*} [Fintype ι] {L : Amb} [NumberField L]

private lemma bound (c : ι → ℂ) (hc : ∀ i, c i ∈ L)
    (a : ι → ℕ) (ha : Function.Injective a) (q : Nat.Primes) :
    ∃ B : ℕ, ∀ (e : Pad q) (ζ : ℂ) (h : ‖e ζ‖ ≤ 1),
      B < orderOf (cpRed q ⟨e ζ, h⟩) → ∀ i,
      ‖e (c i)‖ ≤ ‖e (∑ j, ζ ^ a j * c j)‖ := by
  classical
  letI : Fintype (FinEmb L q) := Fintype.ofFinite _
  choose N hN using fun (v : FinEmb L q) => avoid a ha (fun i => v ⟨c i, hc i⟩)
  refine ⟨Finset.univ.sup N, fun e ζ h ho i => ?_⟩
  simp only [map_sum, map_mul, map_pow]
  exact hN (padRes L e) ⟨e ζ, h⟩
    ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans_lt ho) i

private lemma order_bound (l m : Nat.Primes) (hlm : l ≠ m)
    (t : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (l.val ^ t * m.val ^ t))
    {q : Nat.Primes} (e : Pad q) (h : ‖e ζ‖ ≤ 1) :
    t < orderOf (cpRed q ⟨e ζ, h⟩) := by
  have ord (l m : Nat.Primes) (neq : q ≠ l)
      (hζ : IsPrimitiveRoot ζ (l.val ^ t * m.val ^ t)) :
      t < orderOf (cpRed q ⟨e ζ, h⟩) := by
    refine lt_of_lt_of_le (b := l.val ^ t)
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left l.property.two_le t)) ?_
    apply residue_order_ge (b := m.val ^ t)
    · exact fun hd => neq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp
        (q.property.dvd_of_dvd_pow hd)))
    · exact Nat.mul_pos (pow_pos l.property.pos _) (pow_pos m.property.pos _)
    · exact hζ.map_of_injective e.injective
  by_cases he : q = l
  · exact ord m l (he ▸ hlm) (Nat.mul_comm .. ▸ hζ)
  exact ord l m he hζ

/-- Adjoin an auxiliary root of unity to avoid a finite list.
The adjunction is unramified over L above T, and supplies avoidance
also at any other places with absolute ramification. -/
lemma pole [IsGalois ℚ L] (T : Finset Nat.Primes)
    (Z : Set (ι → ℂ)) (hf : Z.Finite) (hc : ∀ c ∈ Z, ∀ i, c i ∈ L)
    (a : ι → ℕ) (ha : Function.Injective a) (n : ℕ) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (ζ : ℂ),
      L ≤ K ∧ ζ ∈ K ∧ (∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) ∧
      (∀ q ∈ T, Spec.Calm L K q) ∧
      ∀ q, q ∈ T ∨ ¬Unram K q → ∀ e : Pad q,
        LargeResidue K e n ∧ ∀ c ∈ Z, ∀ i,
          ‖e (c i)‖ ≤ ‖e (∑ j, ζ ^ a j * c j)‖ := by
  classical
  obtain ⟨S, hS⟩ := out_finset (cofinite_unram L)
  obtain ⟨l, hl⟩ := fresh T
  obtain ⟨m, hm⟩ := fresh (insert l T)
  simp only [Finset.mem_insert, not_or] at hm
  let U := insert l (insert m (T ∪ S))
  have := hf.fintype
  choose B hB using fun q (c : Z) => bound _ (hc c.1 c.2) a ha q
  let t := max n (U.sup (fun q => Finset.univ.sup (B q)))
  have hpos : 0 < l.val ^ t * m.val ^ t := Nat.mul_pos (pow_pos l.property.pos _) (pow_pos m.property.pos _)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (l.val ^ t * m.val ^ t) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hpos.ne'⟩
  have haζ : ζ ∈ alg := by
    apply mem_algebraicClosure_iff.mpr
    exact .of_pow hpos (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have : NumberField ℚ⟮ζ⟯ := numberField_adjoin (Set.finite_singleton _) (by simpa using haζ)
  let K := hull (L ⊔ ℚ⟮ζ⟯)
  have mem : ζ ∈ K := adjoin_simple_le_iff.mp (le_sup_right.trans (le_hull _))
  have calm (q : Nat.Primes) (h₁ : q ≠ l) (h₂ : q ≠ m) : Spec.Calm L K q := by
    apply calm_root hζ.pow_eq_one
    intro hd
    rcases q.property.dvd_mul.mp hd with hd|hd
    · exact h₁ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp
        (q.property.dvd_of_dvd_pow hd)))
    · exact h₂ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property m.property).mp
        (q.property.dvd_of_dvd_pow hd)))
  refine ⟨K, inferInstance, inferInstance, ζ, le_sup_left.trans (le_hull _), mem,
    ⟨_, hpos, hζ.pow_eq_one⟩,
    fun q hq => calm q (ne_of_mem_of_not_mem hq hl) (ne_of_mem_of_not_mem hq hm.2), ?_⟩
  intro q hq e
  have hu : q ∈ U := by
    by_contra h
    simp only [U, Finset.mem_insert, Finset.mem_union, not_or] at h
    exact (hq.resolve_left h.2.2.1) ((calm q h.1 h.2.1).unram (hS q h.2.2.2))
  have h := (prim_norm hpos.ne' (hζ.map_of_injective e.injective)).le
  have ho := order_bound l m (Ne.symm hm.1) t ζ hζ e h
  refine ⟨largeResidue e n mem h ((le_max_left ..).trans_lt ho), fun c hcz => ?_⟩
  have hle : B q ⟨c, hcz⟩ ≤ t :=
    (Finset.le_sup (f := B q) (Finset.mem_univ _)).trans
      ((Finset.le_sup (f := fun q => Finset.univ.sup (B q)) hu).trans (le_max_right ..))
  exact hB q ⟨c, hcz⟩ e ζ h (hle.trans_lt ho)

end SAV.Bridge
