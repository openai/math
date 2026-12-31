module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link

/-!
# Horizontal compatibility at a fixed table uses call equality
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album

variable {b : Album x U}

variable {a a' : b.Snap}

namespace Snap

open Wall

variable {q : l.Quake} {h : q.SoundWave} {A : Ordnance (q.form h)}
  (a a') (j j' : ℕ) (g g' : Face) (t : q.Table h A)

lemma joint_compare {u v : A.Call}
    (k : (a.joint j g t).compare (a'.joint j' g' t) .still u v) :
    u = v := by
  obtain ⟨z,z',e,rfl,rfl⟩ := k
  exact congrArg t.call (eq_of_heq e.2)

lemma plain_compare {u v : A.Call}
    (k : (a.plain j g t).compare (a'.plain j' g' t) .still u v) :
    u = v :=
  joint_compare a a' j j' g g' t k

end Snap
end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Author
