module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Density
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Passive action equality

Congruence API for the relation on gates used already in
`Circuit.Enlargement.run_congr`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v w
variable {R : Type u} [GateSystem R] (X : R → Type v) [Wires X] {A B C D : R}

/-- Same effect in the presence of any passive register. -/
def RunSame (g h : A ⇝ B) : Prop :=
  ∀ C (x : X (A ◇ C)), run (g ⨷ idG) x = run (h ⨷ idG) x

namespace RunSame

variable {X} {g h : A ⇝ B}

lemma eq (e : RunSame X g h) (x : X A) : run g x = run h x := by
  simpa using congrArg (run rightG) (e _ (x ⊠ vac))

lemma rfl : RunSame X g g := fun _ _ => Eq.refl _

lemma symm (e : RunSame X g h) : RunSame X h g :=
  fun _ _ => (e ..).symm

lemma trans {k : A ⇝ B} (e : RunSame X g h) (f : RunSame X h k) :
    RunSame X g k :=
  fun _ _ => (e ..).trans (f ..)

variable [Coherent R]

lemma seq {i j : B ⇝ C} (e : RunSame X g h) (f : RunSame X i j) :
    RunSame X (g ⨟ i) (h ⨟ j) := by
  intro D x
  rw [show (idG : D ⇝ D) = idG ⨟ idG from (id_seq _).symm,
    ← par_seq_par, ← par_seq_par, run_seq, run_seq, e, f]

lemma inv (e : RunSame X g h) : RunSame X (invG g) (invG h) := by
  intro C x
  apply run_injective (h ⨷ idG)
  have m (i : A ⇝ B) : run (i ⨷ idG) (run (invG i ⨷ idG) x) = x := by circuit
  rw [m h, ← e, m g]

lemma more (e : RunSame X g h) (C : R) :
    RunSame X (g ⨷ (idG : C ⇝ C)) (h ⨷ idG) := by
  intro D x
  apply run_injective assocG
  have m (i : A ⇝ B) :
      run assocG (run ((i ⨷ idG) ⨷ idG) x) = run (i ⨷ idG) (run assocG x) := by circuit
  rw [m, m, e]

lemma par {i j : C ⇝ D} (e : RunSame X g h) (f : RunSame X i j) :
    RunSame X (g ⨷ i) (h ⨷ j) := by
  have m (s : A ⇝ B) (t : C ⇝ D) :
      s ⨷ t = s ⨷ idG ⨟ swapG ⨟ t ⨷ idG ⨟ swapG := by circuit
  rw [m, m h]
  exact (e.more C).seq (.seq .rfl ((f.more B).seq .rfl))

lemma enlarge [∀ A, MetricSpace (X A)]
    {Y : R → Type w} [Wires Y] [∀ A, MetricSpace (Y A)] [IsometricGates Y]
    (e : RunSame X g h) (f : Enlargement X Y) :
    RunSame Y g h :=
  fun C => f.run_congr (e.more C)

end RunSame

end OAI.NumberTheory.Transcendence.PeriodBounds
