module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Entropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Carry entropy on digital wires

Carries cost bounded entropy per wire since they have boundedly many values.
When adding a small shift to an independent uniform label, even less is
lost: the probability of carry is the mean fractional size of the shift,
and entropy goes to zero with that size. The estimate needs no independence
beyond measure preservation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {a b n : ℕ} {ι : Type}

namespace Bits

def carry (x y : Bits a) : Bool := decide (2^a ≤ x.val + y.val)

lemma val_add_carry (x y : Bits a) :
    (x+y).val + 2^a * (carry x y).toNat = x.val + y.val := by
  rcases lt_or_ge (x.val + y.val) (2^a) with h|h
  · simp [carry, not_le.mpr h, ZMod.val_add_of_lt h]
  · simp only [ZMod.val_add_of_le h, carry, decide_eq_true h, Bool.toNat_true, mul_one,
      Nat.sub_add_cancel h]

lemma frac_add_carry (x y : Bits a) :
    (x+y).frac + (carry x y).toNat = x.frac + y.frac := by
  unfold frac
  field_simp
  exact_mod_cast val_add_carry x y

lemma chart_symm_add (h : n = a+b)
    (x y : Bits a) (u v : Bits b) :
    (chart a b h).symm (x,u) + (chart a b h).symm (y,v) =
      (chart a b h).symm (x+y, u+v+↑(carry x y).toNat) := by
  have highc : high (by omega : b ≤ n) ↑(carry x y).toNat =
      2^a * ↑(carry x y).toNat := by
    simpa only [Int.cast_natCast, show n-b = a by omega] using
      high_intCast (by omega : b ≤ n) ↑(carry x y).toNat
  simp only [chart_symm_apply, place, pow_zero, one_mul, map_add, highc]
  have val : ((x+y).val : Bits n) + 2^a * ↑(carry x y).toNat =
      (x.val : Bits n) + y.val := by
    norm_cast
    rw [val_add_carry]
  rw [add_add_add_comm, ← val]
  abel

end Bits

namespace ComplexDigits

def carry (x y : ComplexDigits a ι) : ι → Bool × Bool := fun i =>
  (Bits.carry (x i).1 (y i).1, Bits.carry (x i).2 (y i).2)

def loadCarry (b : ℕ) (f : ι → Bool × Bool) : ComplexDigits b ι := fun i =>
  (↑(f i).1.toNat, ↑(f i).2.toNat)

lemma chart_symm_add (h : n = a+b)
    (x y : ComplexDigits a ι) (u v : ComplexDigits b ι) :
    (chart a b h ι).symm (x,u) + (chart a b h ι).symm (y,v) =
      (chart a b h ι).symm (x+y, u+v+loadCarry b (carry x y)) :=
  funext fun i => Prod.ext
    (Bits.chart_symm_add h (x i).1 (y i).1 (u i).1 (v i).1)
    (Bits.chart_symm_add h (x i).2 (y i).2 (u i).2 (v i).2)
end ComplexDigits

variable {X : Type} [Alphabet X]

lemma ComplexDigits.carry_shannon_le [Finite ι] (x y : X → ComplexDigits a ι) :
    shannon (fun z => ComplexDigits.carry (x z) (y z)) ≤ 2 * Nat.card ι := by
  refine (shannon_le_target _).trans ?_
  simp only [width, Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
  rw [Real.log_mul (by norm_num) (by norm_num), mul_comm]
  gcongr
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma shannon_bool (f : X → Bool) :
    shannon f = Real.binEntropy ((unif X).avg fun x => ((f x).toNat : ℝ)) := by
  unfold shannon Law.H
  rw [← Law.avg_map _ f (fun b => (b.toNat : ℝ))]
  generalize (unif X).map f = μ
  have w := μ.avg_const (1 : ℝ)
  simp only [Law.ent, Law.avg_eq_sum _ _ (Finset.subset_univ _), Fintype.sum_bool,
    Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, smul_eq_mul,
    mul_one, mul_zero, add_zero] at w ⊢
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - μ.weight true = μ.weight false by linarith]
  simp [Real.negMulLog]

lemma Bits.carry_shannon (x y : X → Bits a)
    (e : Equiv.Perm X) (he : ∀ z, x (e z) = x z + y z) :
    shannon (fun z => Bits.carry (x z) (y z)) =
      Real.binEntropy ((unif X).avg fun z => Bits.frac (y z)) := by
  rw [shannon_bool]
  congr 1
  apply add_left_cancel (a := (unif X).avg fun z => Bits.frac (x z))
  conv_lhs =>
    arg 1
    rw [← map_unif e, Law.avg_map]
  rw [← Law.avg_add, ← Law.avg_add]
  exact Law.avg_congr fun z _ => by rw [he, Bits.frac_add_carry]

lemma Bits.carry_shannon_le (x y : X → Bits a)
    (e : Equiv.Perm X) (he : ∀ z, x (e z) = x z + y z)
    {r : ℝ} (hr : r ≤ 2⁻¹) (hy : ∀ z, Bits.frac (y z) ≤ r) :
    shannon (fun z => Bits.carry (x z) (y z)) ≤ Real.binEntropy r := by
  rw [Bits.carry_shannon x y e he]
  have lo := (unif X).avg_nonneg fun z _ => Bits.frac_nonneg (y z)
  have hi := (unif X).avg_le fun z _ => hy z
  exact Real.binEntropy_strictMonoOn.monotoneOn
    ⟨lo, hi.trans hr⟩ ⟨lo.trans hi, hr⟩ hi

lemma ComplexDigits.carry_shannon_small [Finite ι] (x y : X → ComplexDigits a ι)
    (e : Equiv.Perm X) (he : ∀ z, x (e z) = x z + y z)
    {r : ℝ} (hr : r ≤ 2⁻¹)
    (hy : ∀ z i, Bits.frac (y z i).1 ≤ r ∧ Bits.frac (y z i).2 ≤ r) :
    shannon (fun z => ComplexDigits.carry (x z) (y z)) ≤ 2 * Nat.card ι * Real.binEntropy r := by
  let := Fintype.ofFinite ι
  refine ((unif X).H_pi_le _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => Real.binEntropy r + Real.binEntropy r)
    (fun i _ => (shannon_pair_le ..).trans (add_le_add ?_ ?_))) ?_
  · exact Bits.carry_shannon_le _ _ e
      (fun z => congrArg (fun v : ComplexDigits a ι => (v i).1) (he z)) hr (fun z => (hy z i).1)
  · exact Bits.carry_shannon_le _ _ e
      (fun z => congrArg (fun v : ComplexDigits a ι => (v i).2) (he z)) hr (fun z => (hy z i).2)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel
