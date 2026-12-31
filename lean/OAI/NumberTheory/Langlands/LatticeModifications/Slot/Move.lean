module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Grip
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# The slot transfer property at fixed raw speed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

open Filter Scope.Quake
open scoped Ac

variable (D : Vox R p C) (l : S.Scope p)
  (a : S.QuakeShape) (t : ℤ → S.clock.Panel → StringTag p)

/-- Unary slot transfer. At each sufficiently far visit a matching pose
realizes at least the gap against the target cut (up to the speed fee
and arbitrarily small additional tolerance). -/
def Unary (L : Lot S) (y : ℤ → Sb (gen C (L.wire D)))
    (dc fee : ℝ) (n : ℕ) : Prop :=
  ∀ P : Pose (a.play l (t 0)), L.Has n P →
  ∀ ε > (0 : ℝ), ∀ᶠ j in atTop,
    ∃ Q : Pose (a.play l (t j)), L.Has n Q ∧ P.Mark Q ∧
      Grip dc P.pair Q.pair ∧
      gap (L.cut D P) (y 0) ≤ gap (L.cut D Q) (y j) + fee + ε

variable {l}

/-- A list of samples in a box of depths proportional to H. -/
def Lot.Staged (L : Lot S) {q : l.Quake} {N : ℕ} (n : ℕ) (H : ℝ)
    (f : (q.shape.profile false).BoxIdx → ℝ) (B : q.Pair) (P : Fin N → Pose q) : Prop :=
  ∀ i, L.Has n (P i) ∧
    Tags.String.Box (Fr.ideal p) (fun k => H * f k)
      (B.string false) ((P i).pair.string false)

def Lot.sum (L : Lot S) (D : Vox R p C) (H : ℝ) {q : l.Quake} {N : ℕ}
    (P : Fin N → Pose q) : Sb (win H (L.wire D)) :=
  Finset.univ.sup (fun i => genRed H (L.cut D (P i)))

/-- A native box shape for the challenge, and a looser one for the response. -/
structure Depths (p : ℕ) (a : S.QuakeShape) where
  f : (a.profile false).BoxIdx → ℝ
  g : (a.profile false).BoxIdx → ℝ
  nativeF : Profile.Native (p : ℝ) f
  nativeG : Profile.Native (p : ℝ) g
  lt (i) : g i < f i

variable [LocalCore C] [SemTensor C] [TailTensor C]

variable (l)

/-- Binary slot transfer. At sufficiently large center width, for any
pair of lists in boxes one can find matching lists in looser boxes at a
no-smaller width at each sufficiently far visit, realizing at least the
normalized gap (less the fee per pair, and the width tolerance). -/
def Binary (L R' : Lot S) (y : ℤ → Sb (gen C (L.wire D ⊗ₒ R'.wire D)))
    (dc fee : ℝ) (n : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ H in atTop,
  ∀ (dl dr : Depths p a)
    (B : (a.play l (t 0)).Pair)
    (N M : ℕ)
    (P : Fin N → Pose (a.play l (t 0)))
    (Q : Fin M → Pose (a.play l (t 0))),
    L.Staged n H dl.f B P → R'.Staged n H dr.f B Q →
    ∀ᶠ j in atTop, ∃ H' ≥ H,
    ∃ (B' : (a.play l (t j)).Pair)
      (P' : Fin N → Pose (a.play l (t j)))
      (Q' : Fin M → Pose (a.play l (t j))),
      Grip dc B B' ∧
      L.Staged n H' dl.g B' P' ∧ R'.Staged n H' dr.g B' Q' ∧
      (∀ i, (P i).Mark (P' i)) ∧ (∀ i, (Q i).Mark (Q' i)) ∧
      gap ((L.sum D H P).tensor (R'.sum D H Q)) (genRed H (y 0)) / H ≤
        gap ((L.sum D H' P').tensor (R'.sum D H' Q')) (genRed H' (y j)) / H' +
          N * M * fee + ε

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
