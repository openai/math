module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Rat

/-!
# The tower of coefficients Z/pⁿ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ATower

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

instance : Algebra ℤ_[p] (ZMod (p^n)) :=
  (PadicInt.toZModPow n).toAlgebra

lemma smul_base_coeff (r : ℤ_[p]) (x : ZMod (p^n)) :
    r • x = PadicInt.toZModPow n r * x := rfl

abbrev base : ATower p where
  X n := ZMod (p^n)
  kill n x := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  map h := (ZMod.castHom (pow_dvd_pow p h) _).toAddMonoidHom
  map_self x := ZMod.cast_id _ x
  map_map h g x := RingHom.congr_fun (show
    (ZMod.castHom (pow_dvd_pow p h) _).comp (ZMod.castHom (pow_dvd_pow p g) _) =
      ZMod.castHom (pow_dvd_pow p (h.trans g)) _ from Subsingleton.elim _ _) x

lemma base_map {m n : ℕ} (h : m ≤ n) (x : ZMod (p^n)) :
    (base p).map h x = (ZMod.cast x : ZMod (p^m)) := rfl

/-- Canonical map identifying the limit with ℤp. -/
def baseLift : ℤ_[p] →ₗ[ℤ_[p]] (base p).Lim :=
  adicLinear p (liftAdd (fun n => (PadicInt.toZModPow n).toAddMonoidHom)
    (fun {m n} => PadicInt.cast_toZModPow m n))

@[simp] lemma baseLift_apply (x : ℤ_[p]) (n : ℕ) :
    baseLift p x n = PadicInt.toZModPow n x := rfl

lemma baseLift_bijective : Function.Bijective (baseLift p) := by
  constructor
  · intro x y h
    exact PadicInt.ext_of_toZModPow.mp (fun n => congrArg (fun z => z.val n) h)
  intro x
  let f (n : ℕ) : ℤ := ZMod.val (x n)
  have hf (n : ℕ) : (f n : ZMod (p^n)) = x n := by simp [f]
  have hf' (n : ℕ) : (p : ℤ)^n ∣ f (n+1)-f n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      hf n, sub_eq_zero, ← x.compat (Nat.le_succ n)]
    rw [← hf (n+1), base_map, ZMod.cast_intCast (pow_dvd_pow p (Nat.le_succ n))]
  exact ⟨_, Lim.ext fun n =>
    (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hf' n).trans (hf n)⟩

/-- Multiplication of coefficients. -/
def baseMul : (base p).BiHom (base p) (base p) where
  f _ := AddMonoidHom.mul
  comm h x y := map_mul (ZMod.castHom (pow_dvd_pow p h) _) x y

@[simp] lemma baseMul_f (x y : ZMod (p^n)) :
    (baseMul p).f n x y = x*y := rfl

@[simp] lemma baseMul_lim_baseLift (x y : ℤ_[p]) :
    (baseMul p).lim (baseLift p x) (baseLift p y) = baseLift p (x*y) :=
  Lim.ext fun _ => (map_mul (PadicInt.toZModPow _) x y).symm

end OAI.NumberTheory.Transcendence.Deep.ATower
