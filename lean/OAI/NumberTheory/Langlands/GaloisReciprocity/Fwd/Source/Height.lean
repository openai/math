module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model

/-!
# Elementary height accounting

`Small d h x`: denominator clears, and all archimedean absolute values are bounded.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate

variable {K : Type} [Field K]

structure Small (d : ℕ) (h : ℝ) (x : K) : Prop where
  integral : IsIntegral ℤ (d * x)
  arch (σ : K →+* ℂ) : ‖σ x‖ ≤ h

namespace Small

variable {d e : ℕ} {h k : ℝ} {x y : K}

theorem mono (s : Small d h x) (D : d ∣ e) (H : h ≤ k) : Small e k x := by
  refine ⟨?_, fun σ ↦ (s.arch σ).trans H⟩
  obtain ⟨a, rfl⟩ := D
  rw [Nat.cast_mul, mul_right_comm]
  exact s.integral.mul (isIntegral_natCast _)

theorem zero (hh : 0 ≤ h) : Small d h (0 : K) :=
  ⟨by simp [isIntegral_zero], by simp [hh]⟩

theorem one : Small d 1 (1 : K) :=
  ⟨by rw [mul_one]; exact isIntegral_natCast _, by simp⟩

theorem neg (s : Small d h x) : Small d h (-x) :=
  ⟨by rw [mul_neg]; exact s.integral.neg, fun σ ↦ by simpa using s.arch σ⟩

theorem add (s : Small d h x) (t : Small d k y) : Small d (h + k) (x + y) := by
  constructor
  · rw [mul_add]
    exact s.integral.add t.integral
  intro σ
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (s.arch σ) (t.arch σ))

theorem sub (s : Small d h x) (t : Small d k y) : Small d (h + k) (x - y) := by
  rw [sub_eq_add_neg]
  exact s.add t.neg

theorem mul (s : Small d h x) (t : Small e k y) : Small (d * e) (h * k) (x * y) := by
  constructor
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact s.integral.mul t.integral
  intro σ
  rw [map_mul, norm_mul]
  exact mul_le_mul (s.arch σ) (t.arch σ) (norm_nonneg _) ((norm_nonneg _).trans (s.arch σ))

theorem pow (s : Small d h x) (n : ℕ) : Small (d ^ n) (h ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using (one (d := 1) (K := K))
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul s

variable {I : Type} {s : Finset I} {a : I → K}

theorem sum (ha : ∀ i ∈ s, Small d h (a i)) :
    Small d (s.card * h) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact zero le_rfl
  | @insert i s ni ih =>
    simp only [Finset.forall_mem_insert] at ha
    rw [Finset.sum_insert ni, Finset.card_insert_of_notMem ni,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ h]
    exact ha.1.add (ih ha.2)

theorem prod (ha : ∀ i ∈ s, Small d h (a i)) :
    Small (d ^ s.card) (h ^ s.card) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact one
  | @insert i s ni ih =>
    simp only [Finset.forall_mem_insert] at ha
    rw [Finset.prod_insert ni, Finset.card_insert_of_notMem ni, pow_succ', pow_succ']
    exact ha.1.mul (ih ha.2)

theorem bag {l : Multiset I} (ha : ∀ i ∈ l, Small d h (a i)) :
    Small d (l.card * h) (l.map a).sum := by
  induction l using Multiset.induction with
  | empty => simp; exact zero le_rfl
  | cons i l ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ha
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ h]
    exact ha.1.add (ih ha.2)

theorem of_emb {E : LField} {a : E} (s : Small d h (E.emb a)) : Small d h a := by
  constructor
  · apply (isIntegral_algHom_iff E.emb.toIntAlgHom E.emb.injective).mp
    change IsIntegral ℤ (E.emb _)
    simpa using s.integral
  intro σ
  let := σ.toAlgebra
  let := E.emb.toAlgebra
  have : Algebra.IsAlgebraic E A :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ E).injective
  let j : A →ₐ[E] ℂ := IsAlgClosed.lift
  rw [← show j (E.emb a) = σ a from j.commutes a]
  exact s.arch j.toRingHom

theorem natCast (n : ℕ) : Small 1 n (n : K) :=
  ⟨by simpa using isIntegral_natCast n, by simp⟩

theorem inv_natCast [CharZero K] (n : ℕ) (hn : 0 < n) :
    Small n 1 (n : K)⁻¹ := by
  refine ⟨?_, fun σ ↦ ?_⟩
  · rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne')]
    exact isIntegral_one
  · simpa using inv_le_one_of_one_le₀ (show 1 ≤ (n : ℝ) by exact_mod_cast hn)

end Small

theorem lift_fixed (E : LField) (x : A)
    (h : ∀ g : A →+* A, (∀ y, g (E.emb y) = E.emb y) → g x = x) :
    ∃ y, E.emb y = x := by
  let := E.emb.toAlgebra
  have : Algebra.IsAlgebraic E A :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ E).injective
  have : IsAlgClosure E A := ⟨inferInstance, inferInstance⟩
  have : IsGalois E A := ⟨⟩
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) x).mpr
    fun g ↦ h g.toRingHom g.commutes

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem swell_sq (w p) : swell w p ^ 2 = (p.val : ℝ) ^ w := by
  have e : Real.exp (Real.log p.val) = p.val :=
    Real.exp_log (by exact_mod_cast p.prop.pos)
  rw [swell, ← Real.exp_nat_mul, ← e]
  rw [Real.log_exp, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

namespace Model

variable (m : Model ℓ)
variable (p : Nat.Primes)

lemma b_sq : m.b p ^ 2 = (p.val : A) ^ m.w := by
  apply m.σ.injective
  simpa [m.swell_eq] using congrArg (fun x : ℝ => (x : ℂ)) (swell_sq m.w p)

lemma b_int : IsIntegral ℤ (m.b p) :=
  .of_pow (by decide : 0 < 2) (by rw [m.b_sq]; exact (isIntegral_natCast _).pow _)

lemma b_ne : m.b p ≠ 0 := fun h => by
  have : (p.val : A) ^ m.w ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.prop.pos.ne')
  simp [← m.b_sq, h] at this

lemma b_range (σ : A →+* ℂ) :
    1 ≤ ‖σ (m.b p)‖ ∧ ‖σ (m.b p)‖ ≤ (p.val : ℝ) ^ m.w := by
  have pos : 1 ≤ (p.val : ℝ) ^ m.w := one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le)
  have eq : ‖σ (m.b p)‖ ^ 2 = (p.val : ℝ) ^ m.w := by
    rw [← norm_pow, ← map_pow, m.b_sq]; simp
  constructor <;> nlinarith [norm_nonneg (σ (m.b p))]

lemma b_small : Small 1 ((p.val : ℝ) ^ m.w) (m.b p) :=
  ⟨by simpa using m.b_int p, fun σ => (m.b_range p σ).2⟩

lemma b_inv : Small (p.val ^ m.w) 1 (m.b p)⁻¹ := by
  refine ⟨?_, fun σ => ?_⟩
  · rw [Nat.cast_pow, ← m.b_sq, sq, mul_inv_cancel_right₀ (m.b_ne p)]
    exact m.b_int p
  · rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ (m.b_range p σ).1

variable {p}

theorem small_up {z} (hz : z ∈ m.L p) :
    Small (p.val ^ m.w) 1 z :=
  ⟨by
    rw [Nat.cast_pow, ← m.b_sq, sq, mul_assoc]
    exact (m.b_int p).mul ((m.notes _).integral z hz), fun σ ↦ ((m.notes _).unit σ z hz).le⟩

theorem small_down {z} (hz : z ∈ m.L p) :
    Small (p.val ^ m.w) 1 z⁻¹ := by
  refine ⟨?_, fun σ ↦ by simp [(m.notes p).unit σ z hz]⟩
  apply (isIntegral_algHom_iff m.σ.toIntAlgHom m.σ.injective).mp
  change IsIntegral ℤ (m.σ _)
  let j : A →+* ℂ := (starRingEnd ℂ).comp m.σ
  have h : IsIntegral ℤ (j _) := (m.small_up hz).integral.map j.toIntAlgHom
  have : (m.σ z)⁻¹ = conj (m.σ z) := by
    simp [Complex.inv_def, Complex.normSq_eq_norm_sq, m.unit hz]
  simpa [j, this] using h

variable (p)

theorem trace_height (j : ℤ) :
    ∃ x : m.E, m.E.emb x = ((m.L p).map fun z ↦ (m.b p * z) ^ j).sum ∧
      Small (p.val ^ (2 * m.w * (-j).toNat))
        (m.n * (p.val : ℝ) ^ (m.w * j.natAbs)) x := by
  let f (z : A) := (m.b p * z) ^ j
  obtain ⟨x, hx⟩ := lift_fixed m.E ((m.L p).map f).sum (by
    intro g hg
    simpa [f, map_multiset_sum, raw, Multiset.map_map, Function.comp_def] using
      congrArg (fun s ↦ (s.map (· ^ j)).sum) ((m.notes p).invariant g hg))
  refine ⟨x, hx, Small.of_emb ?_⟩
  rw [hx, ← (m.notes p).card]
  apply Small.bag
  intro z hz
  dsimp [f]
  rw [pow_mul, pow_mul (p.val : ℝ)]
  cases j with
  | ofNat n =>
    have plus : Small 1 ((p.val : ℝ) ^ m.w) (m.b p * z) :=
      ⟨by simpa using (m.notes p).integral z hz, fun σ ↦ by
        rw [map_mul, norm_mul, (m.notes p).unit σ z hz, mul_one]
        exact (m.b_range p σ).2⟩
    simpa using plus.pow n
  | negSucc n =>
    rw [two_mul, pow_add, zpow_negSucc, ← inv_pow, mul_inv]
    have le : (1 : ℝ) * 1 ≤ (p.val : ℝ) ^ m.w := by
      rw [one_mul]
      exact one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le)
    simpa using (((m.b_inv p).mul (m.small_down hz)).mono dvd_rfl le).pow (n + 1)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
