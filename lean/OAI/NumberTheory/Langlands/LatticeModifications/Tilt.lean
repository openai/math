module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule

/-!
# Remark-and-blur on poses

The tilt parameter acts on labels from the right, so strings
are shifted by its inverse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Venue.Pose

def Tilt {v : Venue l y} {Z : Finset ℕ} (P Q : v.Pose Z) (j : Z → l.J) : Prop :=
  Q.offset = P.offset ∧ ∀ k, ∃ b, Q.pair k = (P.pair k).window (1,j k,b)

end Venue.Pose

namespace Capsule

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

def Square {r : Station I l y} {A : Badges} (c : Capsule C (r.poses A)) : Prop :=
  ∀ i (P Q : r.poses A i) j, P.Tilt Q j → c.cut i P = c.cut i Q

end Capsule

end OAI.NumberTheory.Langlands.LatticeModifications
