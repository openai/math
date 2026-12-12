module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ReplicaEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationAction

/-!
# AsymptoticSymmetry: late symmetry and approximation, D1 laws (predicates)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
variable {R : Type 1} [GateSystem R] [Coherent R]

lemma amp_stage {B : Reel R} {n : ℕ} (b : B.birth ≤ n) (k : ℕ) :
    (ampR B k).birth ≤ n := by
  induction k with
  | zero => exact b
  | succ k ih => exact both ih ih

/-- Like shutter; here the input is at one stage of a repeated-reel register. -/
def reunite {A B : Reel R} {m n : ℕ} (a : A.birth ≤ m)
    (g : B.obj n ⇝ A.obj m) :
    (k : ℕ) → ((ampR B k).obj n ⇝ A.obj (m+k))
  | 0 => g
  | k+1 => reunite a g k ⨷ reunite a g k ⨟ A.next (ahead a k)

variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]

variable (X) in
structure AsymptoticSymmetry : Prop where
  late {A : Reel R} (p : Rep X A) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ a : A.birth ≤ m, dist (emit a (p ⊠ p)) p < ε
  exact_dup {A : Reel R} {m n} (a : A.birth ≤ m) (mn : m ≤ n)
    (x : X (A.obj m)) :
    emit (a.trans mn) (put a x ⊠ put a x) = put a x
  orbit_small {A : Reel R} (p : Rep X A) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (a : A.birth ≤ m) (j k : ℕ)
      (σ : Equiv.Perm (Sun j)) (τ : Equiv.Perm (Sun k)),
      dist (orbit a σ p) (orbit a τ p) < ε
  together {A B : Reel R} {m n} (a : A.birth ≤ m) (b : B.birth ≤ n)
    (g : B.obj n ⇝ A.obj m) (k : ℕ) (x : X (B.obj n)) :
    perform (amp_stage b k) (ahead a k) (reunite a g k) (amp (put b x) k) =
      put a (run g x)

variable {Y : R → Type 1} [Wires Y] [∀ A, MetricSpace (Y A)] [IsometricGates Y] [Nice Y] [∀ A, Nonempty (Y A)]

/-- Approximation error of z using spectator s. -/
def gap (f : WireEmbedding X Y) {A B : Reel R}
    (p : Rep Y A) (s : Rep X B) (z : Rep X (A ◇ B)) : ℝ :=
  dist (f.reel.send z) (p ⊠ f.reel.send s)

structure AsymptoticEquivariance (f : WireEmbedding X Y) : Prop where
  input : AsymptoticSymmetry X
  supported : AsymptoticSymmetry Y
  transfer {A B C D : Reel R} {m n}
    (a : A.birth ≤ m) (b : B.birth ≤ m)
    (c : C.birth ≤ n) (d : D.birth ≤ n)
    (g : A.obj m ⇝ C.obj n) (h : B.obj m ⇝ D.obj n)
    (p : Rep Y A) (s : Rep X B) (z : Rep X (A ◇ B)) :
    gap f (perform a c g p) (perform b d h s)
      (perform (both a b) (both c d) (g ⨷ h) z) =
      shrink n / shrink m * gap f p s z

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
