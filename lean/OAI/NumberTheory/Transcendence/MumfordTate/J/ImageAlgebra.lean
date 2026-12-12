module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDefs
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Rational algebra structure on the finite adeles

As in `Modularity.Af`, it's literally the restricted product of ℚ_p's
with respect to ℤ_p; here with `PadicInt.subring` in the type
(instead of `GLq.O`, which is also defined as that subring).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Filter

namespace Adeles

scoped instance : Fact (∀ p : Nat.Primes, IsOpen (SetLike.coe (PadicInt.subring p))) :=
  ⟨fun p => by
    rw [← Subtype.range_val (s := SetLike.coe (PadicInt.subring p))]
    exact PadicInt.isOpenEmbedding_coe.isOpen_range⟩

lemma eventually_mem (x : ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, (x : ℚ_[p]) ∈ PadicInt.subring p :=
  (primes_eventually_padic_le_one (isAlgebraic_algebraMap (A := ℚ) x)).mono
    fun _ h => h (algebraMap _ _)

def rational : ℚ →+* AF where
  toFun x := ⟨fun _ => x, eventually_mem x⟩
  map_zero' := RestrictedProduct.ext _ _ fun _ => Rat.cast_zero
  map_one' := RestrictedProduct.ext _ _ fun _ => Rat.cast_one
  map_add' x y := RestrictedProduct.ext _ _ fun _ => Rat.cast_add x y
  map_mul' x y := RestrictedProduct.ext _ _ fun _ => Rat.cast_mul x y

scoped instance : Algebra ℚ AF := rational.toAlgebra

end Adeles

open scoped Adeles

def afEval (p : Nat.Primes) : AF →ₐ[ℚ] ℚ_[p] :=
  { RestrictedProduct.evalRingHom _ p with commutes' := fun _ => rfl }

lemma openEmbedding_afMap : Topology.IsOpenEmbedding afMap :=
  RestrictedProduct.isOpenEmbedding_structureMap (A := fun p : Nat.Primes =>
    SetLike.coe (PadicInt.subring p)) Fact.out

end OAI.NumberTheory.Transcendence.MumfordTate.J
