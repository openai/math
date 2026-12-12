module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Rep
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Eventually

/-!
# Galois arithmetic API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local
open Filter

structure GoodTheory : Prop where
  frame (E : EC ℚ) (p : Nat.Primes) : Nonempty (E.Frame p)
  continuous {E : EC ℚ} {p : Nat.Primes} (b : E.Frame p) :
    Continuous (E.rho b)
  det {E : EC ℚ} {p : Nat.Primes} (b : E.Frame p) :
    (E.rho b).det = cycQ p
  trace_loc {E : EC ℚ} {p : Nat.Primes} (b : E.Frame p) {q : Nat.Primes} (g : GQp q) :
    (E.rho b).tr (loc q g) =
      (E.map (algebraMap ℚ ℚ_[q])).trTate p g
  gives {E : EC ℚ} {p q : Nat.Primes} (b : E.Frame p)
      (hne : q ≠ p) {M : EC ℤ_[q]} (hM : M.Gives E) :
    ((E.rho b).loc q).Unram ∧
      (E.rho b).tr (FrobQ q) = E.a q
  hasse (E : EC ℚ) (q : Nat.Primes) : (E.a q) ^ 2 ≤ 4 * q.val

lemma GoodTheory.eventually (h : GoodTheory) {E : EC ℚ} {p : Nat.Primes} (b : E.Frame p) :
    ∀ᶠ q in cofinite, ((E.rho b).loc q).Unram ∧
      (E.rho b).tr (FrobQ q) = E.a q := by
  filter_upwards [eventually_cofinite_ne p, eventually_gives E] with q hne ⟨M,hM⟩
  exact h.gives b hne hM

end OAI.NumberTheory.Transcendence.Modularity.EC
