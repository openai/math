module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Torsion.Tate

/-! # Compatibility of the finite, adelic and p-adic cyclotomic characters -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.Local

lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..

lemma proj_cycHat (p : Nat.Primes) (g : GQ) :
    ZHat.proj p (cycHat g) = cycQ p.val g := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, ZHat.proj_apply, ← ZHat.mod_prime_pow, mod_cycHat]

lemma cycHat_apply (g : GQ) (p : Nat.Primes) :
    (cycHat g).val p = cycQ p.val g :=
  proj_cycHat p g

end OAI.NumberTheory.Transcendence.Arith.Local
