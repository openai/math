module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex

/-!
# Ramified substitution on traits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace WildSpring

open Wall Polynomial
variable {G : Ground} {R : Roster} {S : Shape R}

structure Branch (G : Ground) where
  e : ℕ+
  u : G.k[X]
  start : u.eval 0 ≠ 0

namespace Branch
variable (b : Branch G)

def f : G.k[X] := X ^ b.e.val * b.u

@[simp] lemma f_zero : b.f.eval 0 = 0 := by
  rw [f,eval_mul,eval_pow,eval_X,zero_pow b.e.pos.ne',zero_mul]

def stretch (n : Option ℕ+) := n.map (b.e * ·)

variable (b : Branch R.toGround)

def trait (T : Trait S) : Trait S where
  q i := (T.q i).comp b.f
  vanishes i := by rw [eval_comp,f_zero,T.vanishes]

def prec (N : Precision S) : Precision S :=
  fun i => b.stretch (N i)

theorem eval_trait {C : Type} [CommSemiring C] [Algebra R.k C] (t : C) (T : Trait S) :
    (b.trait T).eval t = T.eval (aeval t b.f) := funext fun _ => aeval_comp ..

end Branch

end WildSpring
end OAI.NumberTheory.Langlands.LatticeModifications
