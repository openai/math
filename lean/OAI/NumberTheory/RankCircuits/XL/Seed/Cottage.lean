module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Trio
public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane CongruenceSubgroup North Filter
open scoped ModularForm

def Doffs (f : ℍ → ℂ) (m : ℕ) : Prop :=
  ∀ γ ∈ Gamma0 m, f ∣[(1:ℤ)] γ = ω (γ 1 1) • f

def GoodDoff (a : ℕ → ℂ) (t : Nat.Primes → ℤ_[trio]) : Prop :=
  a 1 = 1 ∧
  (∀ n, ‖beam trio (a n)‖ ≤ 1) ∧
  ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ, 0 < n →
    a (q.val * n) + (if q.val ∣ n then ω q * a (n / q.val) else 0) =
      (beam trio).symm (algebraMap _ _ (t q)) * a n

/-- Weight raising to two at three. XL proof obligation. -/
class Cottage : Prop where
  raise {N m : ℕ} (hn : 0 < N) (hm : 3 ∣ m) (dvd : ∃ e : ℕ, m ∣ N * 3^e)
    (f : ModularForm (Gamma1 m) 1) (hf : Doffs f m)
    {t t' : Nat.Primes → ℤ_[trio]}
    (coeff : GoodDoff (fun n ↦ (qExpansion 1 f).coeff n) t)
    (twist : ∀ᶠ q : Nat.Primes in cofinite, t' q = uh q * t q) :
    Classic.Bud trio N t'
