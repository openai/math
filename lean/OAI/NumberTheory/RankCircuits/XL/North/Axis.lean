module
public import OAI.NumberTheory.RankCircuits.XL.North.Pole

/-! # Cyclotomic actions -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section exponent
variable {M : Type*} [Monoid M] {x : M} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma root_nat (hx : x ^ n = 1) (i : ℕ) : x ^ (i : ZMod n).val = x ^ i := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod i hx]

lemma root_add (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a+b).val = x ^ a.val * x ^ b.val := by
  simpa using (root_nat hx (a.val+b.val)).trans (pow_add ..)

lemma root_mul (hx : x ^ n = 1) (a b : ZMod n) :
    x ^ (a*b).val = (x ^ a.val) ^ b.val := by
  simpa using (root_nat hx (a.val*b.val)).trans (pow_mul ..)

omit [NeZero n] in
lemma root_cast (hx : x ^ n = 1) {m : ℕ} [NeZero m] (d : n ∣ m) (b : ZMod m) :
    x ^ (ZMod.castHom d (ZMod n) b).val = x ^ b.val := by
  convert root_nat hx b.val using 3
  simp

end exponent

lemma root_injective {M : Type*} [CommMonoid M] {x : M} {n : ℕ} [NeZero n]
    (hx : IsPrimitiveRoot x n) : Injective (fun a : ZMod n => x ^ a.val) :=
  fun _ _ h => ZMod.val_injective n (hx.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

lemma root_neg {M : Type*} [GroupWithZero M] {x : M} {n : ℕ} [NeZero n]
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← root_add hx]; simp)

lemma root_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) : x ^ (1 : ZMod n).val = x := by simpa using root_nat hx 1

lemma zeta_conj (n : ℕ) : conjInf (zeta n) = (zeta n)⁻¹ := by
  apply arch.injective
  rw [arch_conjInf, map_inv₀, arch_zeta, ← Complex.exp_neg, ← Complex.exp_conj]
  simp [neg_div, map_ofNat]

lemma cycl_ext (g : GQ) (c : ℤ_[p])
    (h : ∀ n : ℕ, g (zeta ((p : ℕ)^n)) = zeta ((p : ℕ)^n) ^ (PadicInt.toZModPow n c).val) :
    (cycl p g : ℤ_[p]) = c := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have hz := primitive_zeta (pow_ne_zero n p.2.ne_zero)
  exact root_injective hz ((cycl_pow p g hz.pow_eq_one).symm.trans (h n))

lemma cycl_conjInf : cycl p conjInf = -1 := by
  refine Units.ext (cycl_ext p _ (-1) fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [zeta_conj, map_neg, map_one, root_neg hz, root_one hz]

lemma cycl₁_conjInf : cycl₁ p conjInf = -1 := by
  ext
  rw [cycl₁_val, cycl_conjInf]
  simp

lemma cast_toZModPow_one (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self _ (by decide : (1:ℕ) ≠ 0)) (ZMod p) (PadicInt.toZModPow 1 x) =
      PadicInt.toZMod x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_of_discreteTopology).comp (continuous_toZModPow _)) continuous_toZMod) ?_
  intro n
  simp

lemma cycl₁_pow (g : GQ) {x : QB} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p g : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow p g (by simpa using hx)

lemma via_primitive (q : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (via q (zeta n)) n :=
  (primitive_zeta hn).map_of_injective (via q).injective

lemma via_contains {n : ℕ} (hn : n ≠ 0) (x : QL p) (hx : x ^ n = 1) :
    ∃ y, via p y = x := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, _, hi⟩ := (via_primitive p hn).eq_pow_of_pow_eq_one hx
  exact ⟨zeta n ^ i, by rw [map_pow, hi]⟩

lemma cycl_pow_loc (q : Nat.Primes) (g : GLoc q) {n : ℕ} {x : QL q} (hx : x ^ (p : ℕ) ^ n = 1) :
    g x = x ^ (PadicInt.toZModPow n (cycl p (loc q g) : ℤ_[p])).val := by
  obtain ⟨x, rfl⟩ := via_contains q (pow_ne_zero n p.2.ne_zero) x hx
  rw [← via_loc, ← map_pow]
  exact congrArg _ (cycl_pow p _ ((via q).injective (by rw [map_pow, hx, map_one])))

lemma cycl₁_pow_loc (q : Nat.Primes) (g : GLoc q) {x : QL q} (hx : x ^ (p : ℕ) = 1) :
    g x = x ^ (cycl₁ p (loc q g) : ZMod p).val := by
  rw [cycl₁_val, ← cast_toZModPow_one, root_cast hx]
  exact cycl_pow_loc p q g (by simpa using hx)
