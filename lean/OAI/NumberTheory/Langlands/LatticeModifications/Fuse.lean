module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.FrameStill

/-!
Depth-preserved rigidity across moving tags.

The panel hypothesis `Blends`: each stationary tag is exactly locked.
Each moving tag is congruent *in every Witt digit* to p through the
precision (signet polynomial zero there).

Consumers take `Fuse` as a single global hypothesis. Producer separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p} {I : Type}

def Tag.Faint (z : StringTag p) (d : ℝ) : Prop :=
  z.α - p.val ∈ Tags.integralDepth p (Tilt p (Cp p)) d

def Signet.Blends (b : Signet l I) (z z' : I → S.clock.Panel → StringTag p) : Prop :=
  ∀ i j,
    (z i j = z' i j ∧ lockAt l.field (z i j) b.t (b.q i j) (b.N i j)) ∨
    (b.q i j = 0 ∧ ∃ n : ℕ+, b.N i j = some n ∧
      (z i j).Faint (n * b.depth) ∧ (z' i j).Faint (n * b.depth))

open FieldSetup.Scope.Quake

variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

structure Crown.Fuses : Prop where
  still {z z' : g.Tags} : D.stamp.Blends z z' →
    ∀ {x : g.Sites z} {y : g.Sites z'} {d : ℝ}, 0 < d →
      (∀ i, FrameStill d (x i) (y i)) → k.loc z x = k.loc z' y
  touch : ¬ p.val ∣ S.n → ∀ {z z' : g.Tags}, D.stamp.Blends z z' →
    (∀ i j, Associated (z i j).α (z' i j).α) →
      ∀ {x : g.Sites z} {y : g.Sites z'}, (∀ i, Touch ⊥ (x i) (y i)) →
        k.loc z x = k.loc z' y

def Crown.Fuse : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}
    {D : Diadem g} (k : Crown D), k.Fuses

end OAI.NumberTheory.Langlands.LatticeModifications
