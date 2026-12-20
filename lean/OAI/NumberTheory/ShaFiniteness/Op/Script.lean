module
public import OAI.NumberTheory.ShaFiniteness.Op.Basic

/-!
# Structural parameters and powers

Bundled parameters shared in a square. Choose prime powers of any prescribed signed cost in
an additive way; we will prove the choice specification for infinite precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

structure Script where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  [galois : IsGalois ℚ K]
  S : NSA.Obj.{0}
  n : ℕˢ
  [idx : HIdx S]
  [ne : Nonempty S]
  [fits : Fits S n]

attribute [instance] Script.field Script.numberField Script.galois Script.idx Script.ne
  Script.fits

def qExponent (n : ℕˢ) (p : Nat.Primes) : ℝ →+ ℤˢ :=
  Classical.epsilon fun f => ∀ d : ℝ,
    HasSt ((f d : ℝˢ) / n) (d / Real.log p.val)

def qScalar {K : Type} [Field K] (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : Hy K :=
  ★[k := qExponent n p d]((p.val : K)^k)

namespace Op
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

def qpow (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : Op S K G := scalar (qScalar n p d)

def DivAt (n : ℕˢ) {p : Nat.Primes} (v : FinEmb K p) (d : ℝ) (A : Op S K G) : Prop :=
  (qpow n p (-d) * A).IntegralAt v

end Op
end OAI.NumberTheory.ShaFiniteness
