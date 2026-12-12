module

import Mathlib.Data.Rat.Cast.Lemmas

public import OAI.NumberTheory.Transcendence.Eff.AlgOps
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Algebra.Rat

/-!
# Effective arithmetic

The usual arithmetic on naturals, integers, rationals; casts; rational
algebra map; integer powers; rounding.

As usual, natural numbers use `Eff`'s standard representation (partial
recursive programs producing them), integers are via positive/negative
parts and rationals via numerator and denominator.

Rational casts: `eff` knows rational casts to division rings and rational
algebra maps into division rings. See also `can_algebraMap_rat_enum`
(for enumerable ℚ-algebras; not automatic).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v

/-! ## Some more operations on naturals -/

@[effect] theorem eff_nat_gcd : Eff Nat.gcd := by
  eff_rec ih on m n => m
  eff_cases h : m = 0
  · eff
  · rw [h, Nat.gcd_zero_left]
    eff
  · rw [Nat.gcd_rec]
    eff_apply ih _ _ (Nat.mod_lt n (by omega : 0 < m)) <;> eff

@[effect] theorem eff_nat_lcm : Eff Nat.lcm := by
  unfold Nat.lcm
  eff

@[effect] theorem eff_nat_coprime : Eff Nat.Coprime := by
  unfold Nat.Coprime
  eff

@[effect] theorem eff_nat_factorial : Eff Nat.factorial := by
  eff_apply can_nat_induction (fun n => getE n.factorial)
  · rw [Nat.factorial_zero]
    eff
  · eff_intro n _
    rw [Nat.factorial_succ]
    eff

@[effect] theorem eff_nat_choose : Eff Nat.choose := by
  eff_apply can_nat_induction (fun n => getE (Nat.choose n))
  · eff_intro k
    eff_destruct! k with [] [k] <;> rw [Nat.choose] <;> eff
  · eff_intro n _ k
    eff_destruct! k with [] [k] <;> rw [Nat.choose] <;> eff

/-! ## Integers -/

@[effect] theorem eff_int_ofNat : Eff Int.ofNat := by
  eff_intro n
  eff_rep
  eff_via (n, 0)
  · eff
  · simp

@[effect] theorem eff_int_negSucc : Eff Int.negSucc := by
  eff_intro n
  eff_change getE ((0 : ℕ), n.succ)
  eff

@[effect] theorem eff_int_zero : Eff (0 : ℤ) := by
  eff_change getE (Int.ofNat 0)
  eff

@[effect] theorem eff_int_one : Eff (1 : ℤ) := by
  eff_change getE (Int.ofNat 1)
  eff

@[effect] theorem eff_int_natCast : Eff (Nat.cast (R := ℤ)) := eff_int_ofNat

@[effect] theorem eff_int_toNat : Eff Int.toNat := by
  eff_intro (x, h)
  eff_rep at h
  eff_apply h eff_fst

@[effect] theorem eff_int_neg : Eff (fun x : ℤ => -x) := by
  eff_intro (x, h)
  eff_rep at h
  eff_rep
  rw [neg_neg]
  eff_split
  · eff_apply h eff_snd
  · eff_apply h eff_fst

@[effect] theorem can_int_le : Can (decLeE ℤ) := by
  eff_intro x y
  eff_via x.toNat ≤ y.toNat ∧ (-y).toNat ≤ (-x).toNat
  · eff
  · exact propext (by omega)

@[effect] theorem can_int_eq : Can (decEqE ℤ) := by
  eff_apply can_eq_of_le
  eff

@[effect] theorem splitOn_int :
    Can (INPUT x : ℤ, ALL A : ETask,
      eCase (INPUT n : ℕ, ALL _ : x = n, A) ⟶ₑ
      eCase (INPUT n, ALL _ : x = Int.negSucc n, A) ⟶ₑ
      splitOnE x A) := by
  eff_intro x A pos neg
  eff_change A
  eff_cases h : 0 ≤ x
  · eff
  · eff_apply pos x.toNat (by omega)
    eff
  · eff_apply neg ((-x).toNat - 1) (by omega)
    eff

@[effect] theorem can_int_rec :
    Can (ALL (α : ℤ → Type u) [∀ x, ERep (α x)], getE (@Int.rec α)) := by
  eff_intro α _ (p,h) (n,k) x
  eff_destruct! x with [m] [m]
  · eff_apply h m
    eff
  · eff_apply k m
    eff

@[effect] theorem can_enum_int : Can (enumerate ℤ) := by
  eff_apply can_enum_surj (ℕ ⊕ ℕ) ℤ (Sum.elim Int.ofNat Int.negSucc)
  · rintro (n | n)
    · exact ⟨Sum.inl n, rfl⟩
    · exact ⟨Sum.inr n, rfl⟩
  · eff
  · eff

@[effect] theorem eff_int_natAbs : Eff Int.natAbs := by
  eff_expand Int.natAbs
  eff

@[effect] theorem eff_int_subNatNat : Eff Int.subNatNat := by
  eff_expand Int.subNatNat
  eff

@[effect] theorem eff_int_negOfNat : Eff Int.negOfNat := by
  eff_expand Int.negOfNat
  eff

@[effect] theorem eff_int_add_fn : Eff Int.add := by
  eff_expand Int.add
  eff

@[effect] theorem eff_int_mul_fn : Eff Int.mul := by
  eff_expand Int.mul
  eff

@[effect] theorem eff_int_ediv : Eff Int.ediv := by
  eff_expand Int.ediv
  eff

@[effect] theorem eff_int_emod : Eff Int.emod := by
  eff_expand Int.emod
  eff

@[effect] theorem eff_int_add : Eff (fun x y : ℤ => x + y) := eff_int_add_fn
@[effect] theorem eff_int_mul : Eff (fun x y : ℤ => x * y) := eff_int_mul_fn
@[effect] theorem eff_int_div : Eff (fun x y : ℤ => x / y) := eff_int_ediv
@[effect] theorem eff_int_mod : Eff (fun x y : ℤ => x % y) := eff_int_emod

@[effect] theorem eff_int_dvd : Eff (fun x y : ℤ => x ∣ y) := by
  eff_intro x y
  rw [Int.dvd_iff_emod_eq_zero]
  eff

@[effect] theorem eff_int_sign : Eff Int.sign := by
  eff_expand Int.sign
  eff

@[effect] theorem eff_int_succ : Eff Int.succ := by
  eff_expand Int.succ
  eff

@[effect] theorem eff_int_pred : Eff Int.pred := by
  eff_expand Int.pred
  eff

@[effect] theorem eff_int_gcd : Eff Int.gcd := by
  eff_expand Int.gcd
  eff

@[effect] theorem eff_int_lcm : Eff Int.lcm := by
  eff_expand Int.lcm
  eff

@[effect] theorem eff_int_tdiv : Eff Int.tdiv := by
  eff_expand Int.tdiv
  eff

@[effect] theorem eff_int_tmod : Eff Int.tmod := by
  eff_expand Int.tmod
  eff

@[effect] theorem eff_int_fdiv : Eff Int.fdiv := by
  eff_expand Int.fdiv
  eff

@[effect] theorem eff_int_fmod : Eff Int.fmod := by
  eff_expand Int.fmod
  eff

@[effect] theorem eff_int_bdiv : Eff Int.bdiv := by
  eff_expand Int.bdiv
  eff

@[effect] theorem eff_int_bmod : Eff Int.bmod := by
  eff_expand Int.bmod
  eff

@[effect] theorem eff_nat_divExact : Eff Nat.divExact := by
  unfold Nat.divExact
  eff

@[effect] theorem eff_int_divExact : Eff Int.divExact := by
  unfold Int.divExact
  eff

/-! ## Integer powers, casts -/

@[effect] theorem can_zpow :
    Can (ALL (R : Type u) [ERep R] [DivInvMonoid R],
      getE (fun (x : R) (n : ℕ) => x ^ n) ⟶ₑ getE (fun x : R => x⁻¹) ⟶ₑ
      getE (fun (x : R) (m : ℤ) => x ^ m)) := by
  eff_intro R _ _ _ _ x m
  eff_destruct! m with [n] [n]
  · rw [zpow_natCast]
    eff
  · rw [zpow_negSucc]
    eff

@[effect] theorem can_zsmul :
    Can (ALL (R : Type u) [ERep R] [SubNegMonoid R],
      smulOps ℕ R ⟶ₑ getE (fun x : R => -x) ⟶ₑ smulOps ℤ R) := by
  eff_intro R _ _ _ _ m x
  eff_destruct! m with [n] [n]
  · rw [natCast_zsmul]
    eff
  · rw [negSucc_zsmul]
    eff

@[effect] theorem can_intCast :
    Can (ALL (R : Type u) [ERep R] [AddGroupWithOne R],
      getE (Nat.cast (R := R)) ⟶ₑ getE (fun x : R => -x) ⟶ₑ
      getE (Int.cast (R := R))) := by
  eff_intro R _ _ _ _ m
  eff_destruct! m with [n] [n]
  · rw [Int.cast_natCast]
    eff
  · rw [Int.cast_negSucc]
    eff

@[effect] theorem can_intCastRingHom :
    Can (ALL (R : Type u) [ERep R] [NonAssocRing R],
      getE (Int.cast (R := R)) ⟶ₑ getE (Int.castRingHom R)) := by
  eff_intro R _ _ h
  eff_apply h

@[effect] theorem can_intCastAddHom :
    Can (ALL (R : Type u) [ERep R] [AddGroupWithOne R],
      getE (Int.cast (R := R)) ⟶ₑ getE (Int.castAddHom R)) := by
  eff_intro R _ _ h
  eff_apply h

@[effect] theorem can_algebraMap_int :
    Can (ALL (R : Type u) [ERep R] [Ring R] [Algebra ℤ R],
      getE (Int.cast (R := R)) ⟶ₑ getE (algebraMap ℤ R)) := by
  eff_intro R _ _ _ _
  rw [Subsingleton.elim (algebraMap ℤ R) (Int.castRingHom R)]
  eff

/-! ## Rationals -/

@[effect] theorem eff_rat_num : Eff Rat.num := by
  eff_intro (q, h)
  eff_rep at h
  eff_apply h eff_fst

@[effect] theorem eff_rat_den : Eff Rat.den := by
  eff_intro (q, h)
  eff_rep at h
  eff_apply h eff_snd

@[effect] theorem eff_rat_mk : Eff (@Rat.mk') := by
  eff_intro n d _ _
  eff_change getE (n, d)
  eff

@[effect] theorem eff_rat_zero : Eff (0 : ℚ) := by
  eff_change getE ((0 : ℤ), (1 : ℕ))
  eff

@[effect] theorem eff_rat_one : Eff (1 : ℚ) := by
  eff_change getE ((1 : ℤ), (1 : ℕ))
  eff

@[effect] theorem eff_rat_ofInt : Eff Rat.ofInt := by
  unfold Rat.ofInt
  eff

@[effect] theorem eff_rat_normalize : Eff (@Rat.normalize) := by
  eff_intro n d _
  rw [Rat.normalize_eq]
  eff

@[effect] theorem eff_mkRat : Eff mkRat := by
  eff_expand mkRat
  eff

@[effect] theorem eff_rat_divInt : Eff Rat.divInt := by
  eff_expand Rat.divInt inline
  eff

@[effect] theorem eff_rat_add : Eff (fun x y : ℚ => x + y) := by
  eff_intro x y
  rw [Rat.add_def]
  eff

@[effect] theorem eff_rat_mul : Eff (fun x y : ℚ => x * y) := by
  eff_intro x y
  rw [Rat.mul_def]
  eff

@[effect] theorem eff_rat_neg : Eff (fun x : ℚ => -x) := by
  eff_intro x
  rw [Rat.neg_def]
  eff

@[effect] theorem eff_rat_inv : Eff (fun x : ℚ => x⁻¹) := by
  eff_intro x
  rw [Rat.inv_def]
  eff

@[effect] theorem can_rat_le : Can (decLeE ℚ) := by
  eff_intro x y
  rw [Rat.le_iff]
  eff

@[effect] theorem can_rat_eq : Can (decEqE ℚ) := by
  eff_apply can_eq_of_le
  eff

@[effect] theorem can_enum_rat : Can (enumerate ℚ) := by
  eff_apply can_enum_surj (ℤ × ℤ) ℚ (fun z => Rat.divInt z.1 z.2)
  · exact fun q => ⟨(q.num, q.den), Rat.num_divInt_den q⟩
  · eff
  · eff

@[effect] theorem splitOn_rat :
    Can (INPUT q : ℚ, ALL A : ETask,
      eCase (INPUT n d, ALL h h', ALL (_ : q = ⟨n, d, h, h'⟩), A) ⟶ₑ
      splitOnE q A) := by
  eff_intro q A k
  eff_change A
  eff_apply k q.num q.den q.den_nz q.reduced rfl <;> eff

@[effect] theorem can_rat_rec :
    Can (ALL (α : ℚ → Type u) [∀ q, ERep (α q)], getE (@Rat.rec α)) := by
  eff_intro α _ (k,alg) q
  eff_apply alg q.num q.den q.den_nz q.reduced <;> eff

/-! ## Rational actions and casts -/

@[effect] theorem can_ratCast :
    Can (ALL (K : Type u) [ERep K] [DivisionRing K],
      getE (Int.cast (R := K)) ⟶ₑ getE (Nat.cast (R := K)) ⟶ₑ
      getE (fun x y : K => x / y) ⟶ₑ
      getE (Rat.cast (K := K))) := by
  eff_intro K _ _ _ _ _ q
  rw [Rat.cast_def]
  eff

@[effect] theorem can_ratCastHom :
    Can (ALL (K : Type u) [ERep K] [DivisionRing K] [CharZero K],
      getE (Rat.cast (K := K)) ⟶ₑ getE (Rat.castHom K)) := by
  eff_intro K _ _ _ h
  eff_apply h

@[effect] theorem can_algebraMap_rat :
    Can (ALL (K : Type u) [ERep K] [DivisionRing K] [Algebra ℚ K],
      getE (Rat.cast (K := K)) ⟶ₑ getE (algebraMap ℚ K)) := by
  eff_intro K _ _ _ _ q
  have h := map_ratCast (algebraMap ℚ K) q
  rw [Rat.cast_id] at h
  rw [h]
  eff

@[effect] theorem can_smul_rat :
    Can (ALL (K : Type u) [ERep K] [DivisionRing K],
      getE (Rat.cast (K := K)) ⟶ₑ getE (fun x y : K => x * y) ⟶ₑ
      smulOps ℚ K) := by
  eff_intro K _ _ _ _ q x
  rw [Rat.smul_def]
  eff

theorem can_smul_rat_enum :
    Can (ALL (M : Type u) [ERep M] [AddCommGroup M] [Module ℚ M],
      addGroupOps M ⟶ₑ semiEqE M ⟶ₑ enumerate M ⟶ₑ smulOps ℚ M) := by
  eff_intro M _ _ _ _ _ _ q x
  eff_search_eq fun y => q.den • y = q.num • x
  · intro y
    beta_reduce
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      ← Rat.den_mul_eq_num, mul_smul]
    have hi : Function.LeftInverse (fun y : M => (q.den : ℚ)⁻¹ • y)
        (fun y => (q.den : ℚ) • y) :=
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr q.den_ne_zero)
    exact hi.injective.eq_iff
  · eff
  · eff

theorem can_algebraMap_rat_enum :
    Can (ALL (R : Type u) [ERep R] [Ring R] [Algebra ℚ R],
      enumRing R ⟶ₑ getE (algebraMap ℚ R)) := by
  eff_intro R _ _ _ _
  eff_apply can_algebraMap_of_smul
  · eff_apply can_smul_rat_enum <;> eff
  · eff

@[effect] theorem eff_rat_ofScientific : Eff Rat.ofScientific := by
  unfold Rat.ofScientific
  eff

@[effect] theorem eff_scientific_rat :
    Eff (@OfScientific.ofScientific ℚ _) := eff_rat_ofScientific

@[effect] theorem can_scientific :
    Can (ALL (K : Type u) [ERep K] [DivisionRing K],
      getE (Rat.cast (K := K)) ⟶ₑ getE (@OfScientific.ofScientific K _)) := by
  eff_intro K _ _ _ m s e
  rw [← Rat.cast_ofScientific]
  eff

/-! ## Rounding -/

@[effect] theorem eff_rat_floor : Eff Rat.floor := by
  eff_intro q
  rw [Rat.floor_def]
  eff

@[effect] theorem eff_rat_ceil : Eff Rat.ceil := by
  unfold Rat.ceil
  eff

@[effect] theorem can_int_floor :
    Can (ALL (R : Type u) [ERep R] [Ring R] [LinearOrder R] [FloorRing R],
      decLeE R ⟶ₑ getE (Int.cast (R := R)) ⟶ₑ getE (fun x : R => ⌊x⌋)) := by
  eff_intro R _ _ _ _ _ _ x
  eff_search_eq fun z : ℤ => ↑z ≤ x ∧ x < ↑(z+1)
  · intro z
    simp only [Int.cast_add, Int.cast_one, ← Int.floor_eq_iff]
    exact eq_comm
  · eff
  · eff

@[effect] theorem can_int_ceil :
    Can (ALL (R : Type u) [ERep R] [Ring R] [LinearOrder R] [FloorRing R],
      decLeE R ⟶ₑ getE (Int.cast (R := R)) ⟶ₑ getE (fun x : R => ⌈x⌉)) := by
  eff_intro R _ _ _ _ _ _ x
  eff_search_eq fun z : ℤ => ↑(z-1) < x ∧ x ≤ ↑z
  · intro z
    simp only [Int.cast_sub, Int.cast_one, ← Int.ceil_eq_iff]
    exact eq_comm
  · eff
  · eff

@[effect] theorem can_nat_floor :
    Can (ALL (R : Type u) [ERep R] [Semiring R] [LinearOrder R] [FloorSemiring R],
      decLeE R ⟶ₑ getE (Nat.cast (R := R)) ⟶ₑ getE (fun x : R => ⌊x⌋₊)) := by
  eff_intro R _ _ _ _ _ _ x
  eff_cases h : 0 ≤ x
  · rw [← Nat.cast_zero]
    eff
  · eff_search_eq fun n : ℕ => ↑n ≤ x ∧ x < ↑(n+1)
    · intro n
      simp only [Nat.cast_add, Nat.cast_one, ← Nat.floor_eq_iff h]
      exact eq_comm
    · eff
    · eff
  · have e : ⌊x⌋₊ = 0 := FloorSemiring.floor_of_neg (lt_of_not_ge h)
    rw [e]
    eff

@[effect] theorem can_nat_ceil :
    Can (ALL (R : Type u) [ERep R] [Semiring R] [PartialOrder R] [FloorSemiring R],
      decLeE R ⟶ₑ getE (Nat.cast (R := R)) ⟶ₑ getE (fun x : R => ⌈x⌉₊)) := by
  eff_intro R _ _ _ _ _ _ x
  eff_search_eq fun n : ℕ => x ≤ ↑n ∧ (n = 0 ∨ ¬ x ≤ ↑(n - 1))
  · intro n
    simp only [← Nat.ceil_le]
    omega
  · eff
  · eff

@[effect] theorem can_int_fract :
    Can (ALL (R : Type u) [ERep R] [Ring R] [LinearOrder R] [FloorRing R],
      getE (Int.cast (R := R)) ⟶ₑ getE (fun x : R => ⌊x⌋) ⟶ₑ
      getE (fun x y : R => x - y) ⟶ₑ getE (fun x : R => Int.fract x)) := by
  unfold Int.fract
  eff

@[effect] theorem can_round :
    Can (ALL (R : Type u) [ERep R] [Ring R] [LinearOrder R] [FloorRing R],
      ringOps R ⟶ₑ decLeE R ⟶ₑ getE (@round R _ _ _)) := by
  unfold round
  eff

/-! ## Tests -/

example : Can (enumRing ℤ ∧ₑ enumField ℚ) := by eff

example : Eff (fun x : ℚ => round (3.25 + x ^ (-⌊x⌋))) := by eff

example :
    Can (ALL (K : Type u) [ERep K] [Field K] [CharZero K],
      fieldOps K ⟶ₑ getE (fun q => algebraMap ℚ K q + q • (1 / 2 : K))) := by
  eff

end OAI.NumberTheory.Transcendence.Effective
