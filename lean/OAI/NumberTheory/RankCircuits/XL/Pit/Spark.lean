module
public import OAI.NumberTheory.RankCircuits.XL.North.Current
public import OAI.NumberTheory.RankCircuits.XL.Gal.Thin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

abbrev F (p : Nat.Primes) := ZMod p
abbrev G (p : Nat.Primes) := GLoc p

def χ (p : Nat.Primes) : G p →* ℤ_[p] :=
  (Units.coeHom _).comp (locCyc p p)

def ω (p : Nat.Primes) : G p →* F p :=
  PadicInt.toZMod.toMonoidHom.comp (χ p)

lemma χ_cycl (g : G p) : χ p g = (cycl p (loc p g) : ℤ_[p]) := rfl

lemma ω_cycl (g : G p) : ω p g = (cycl₁ p (loc p g) : F p) := rfl

lemma red_χ (g : G p) : PadicInt.toZMod (χ p g) = ω p g := rfl

lemma χ_cont (p : Nat.Primes) : Continuous (χ p) :=
  Units.continuous_val.comp ((continuous_cycl p).comp (continuous_loc p))

lemma ω_cont (p : Nat.Primes) : Continuous (ω p) :=
  continuous_toZMod.comp (χ_cont p)

lemma char_ne {R : Type*} [MonoidWithZero R] [Nontrivial R] (r : G p →* R) (g : G p) :
    r g ≠ 0 := (r.toHomUnits g).ne_zero

lemma char_inv (r : G p →* F p) (g : G p) : r g⁻¹ = (r g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cancel, map_one]

lemma ω_prim (p : Nat.Primes) : IsPrimitiveRoot (ω p (tau p)) ((p : ℕ)-1) :=
  primitive_cycl₁_tau p

lemma ω_tau (hp : 2 < (p : ℕ)) : ω p (tau p) ≠ 1 := (ω_prim p).ne_one (by omega)

lemma ω_wild {g : G p} (hg : g ∈ wild p) : ω p g = 1 := by
  rw [ω_cycl, cycl₁_wild p hg, Units.val_one]

def μ (a : F p) : QL p := via p (zeta p) ^ a.val

private lemma root_p (p : Nat.Primes) : via p (zeta p) ^ (p : ℕ) = 1 :=
  (via_primitive p p.2.ne_zero).pow_eq_one

lemma μ_add (a b : F p) : μ (a+b) = μ a * μ b := root_add (root_p p) a b

lemma μ_mul (a b : F p) : μ (a*b) = μ a ^ b.val := root_mul (root_p p) a b

lemma μ_zero : μ (0 : F p) = 1 := by simp [μ]

lemma μ_one : μ (1 : F p) = via p (zeta p) := root_one (root_p p)

lemma μ_neg (a : F p) : μ (-a) = (μ a)⁻¹ := root_neg (root_p p) a

lemma μ_sub (a b : F p) : μ (a-b) = μ a / μ b := by
  rw [sub_eq_add_neg, μ_add, μ_neg, div_eq_mul_inv]

lemma μ_pow (a : F p) : μ a ^ (p : ℕ) = 1 := by
  rw [μ, pow_right_comm, root_p, one_pow]

lemma μ_inj : Injective (μ (p := p)) := root_injective (via_primitive p p.2.ne_zero)

lemma μ_hits {x : QL p} (hx : x ^ (p : ℕ) = 1) : ∃ a, μ a = x := by
  obtain ⟨i,_,hi⟩ := (via_primitive p p.2.ne_zero).eq_pow_of_pow_eq_one hx
  exact ⟨i, (root_nat (root_p p) i).trans hi⟩

lemma μ_ne (a : F p) : μ a ≠ 0 := by
  intro h
  have := μ_pow a
  rw [h, zero_pow p.2.ne_zero] at this
  exact zero_ne_one this

lemma μ_act (g : G p) (a : F p) : g (μ a) = μ (ω p g * a) := by
  rw [cycl₁_pow_loc p p g (μ_pow _), mul_comm, μ_mul, ω_cycl]

lemma μ_norm (a : F p) : ‖μ a‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one p.2.ne_zero |>.mp
  rw [← norm_pow, μ_pow, norm_one, one_pow]

lemma μ_primitive {a : F p} (ha : a ≠ 0) : IsPrimitiveRoot (μ a) p :=
  (via_primitive p p.2.ne_zero).pow_of_coprime _
    (p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha)) (ZMod.val_lt _))).symm

lemma μ_dist {a : F p} (ha : a ≠ 0) :
    ‖μ a - 1‖ ^ ((p : ℕ)-1) = ‖((p : ℕ) : QL p)‖ := by
  simpa only [pow_one, Nat.totient_prime p.2] using
    primitive_norm_pow p (n := 1) (by decide) (z := μ a) (by rw [pow_one]; exact μ_primitive ha)

end OAI.NumberTheory.RankCircuits.XL.Pit
