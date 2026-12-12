module
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Disk
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Liftable
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence

/-!
# Horizontal disk interpolation

For a descending chain satisfying normality and symmetry hypotheses, interpolation on Veronese
disks implies interpolation on horizontal disks with uniformly shrinking frame variations.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open FullRegister Register Growth
open scoped Alphabet

/-- Veronese-to-horizontal upgrade. -/
def HorizontalExtension : Prop :=
  ∀ [StateSpace.Facts] [Microstates.Ready] {ι : Type} {M : DigitScale ι} {d : ℕ}
    (x : Fin d → FullRegister M Unit), d ≠ 0 →
    Antitone x →
    (∀ i, Tight (x i)) →
    (∀ i, Maxwell M (x i)) →
    (∀ i, Liftable (x i)) →
    (∀ i j, LimitState.Normal (x i) (x j)) →
    VeroneseDisk x → Flow x

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
