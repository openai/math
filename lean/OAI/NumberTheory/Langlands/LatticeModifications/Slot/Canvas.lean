module

public import OAI.NumberTheory.Langlands.InterpolateGlass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Root.Uniform
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Supply

/-!
# Slot blade target on chamber canvases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac
open Filter BLine Cyc
open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
open Scope.Quake
local notation "o" => Cyc.base p 0
variable {a : S.QuakeShape}
  {T δ D : ℝ} {target : Set (Cyc.K p)}
  {H : Chamber (base p 0) target T δ D}

/-- An analytic family of poses within the admitted tier of this lot.
The tag schedule is common input to allow specializing to several
families on the same visit geometry. -/
structure Canvas (l : S.Scope p) (a : S.QuakeShape) (L : Lot S) (n : ℕ)
    (H : Chamber (base p 0) target T δ D)
    (τ : H.Point → S.clock.Panel → StringTag p) where
  pose (z : H.Point) : Pose (a.play l (τ z))
  fixed (x y : H.Point) : (pose x).offset = (pose y).offset
  has (z) : L.Has n (pose z)
  reg : RegularPairs H.root_spec.ring (fun z => (pose z).pair)

/-- Pose comparison to depth. -/
structure Pose.Seen {τ τ' : S.clock.Panel → StringTag p} (d : ℝ)
    (P : Pose (a.play l τ)) (Q : Pose (a.play l τ')) : Prop where
  grip : Grip d P.pair Q.pair
  offset : P.offset = Q.offset

variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

variable (d : Diary p C) (V : Vox R p C)

/-- Solo analytic comparison requirement; the error is before the factor
of two in barrier comparison. `k` is a depth factor: the valuation bound
must work even with sample data at any sufficiently close actual pose. -/
def Solo (l : S.Scope p) (a : S.QuakeShape) (L : Lot S) (n : ℕ) (fee : ℝ) : Prop :=
  ∀ g : Glass d (L.wire V),
  ∃ k > 0, ∀ {target T δ D} (H : Chamber o target T δ D) {τ}
    (c : Canvas l a L n H τ),
    ∃ f, WPSHOn H.openSet f ∧ ∀ z : H.Point,
      let h := H.width (pt z.1)
      ∀ {τ'} (P : Pose (a.play l τ')), Pose.Seen (k*h) (c.pose z) P →
        |f z.1 - g.cost z.1 h (genRed h (L.cut V P))| ≤ h * (fee * g.amp)

/-- Paired-array version. -/
def Duet (l : S.Scope p) (a : S.QuakeShape) (L L' : Lot S) (n : ℕ) (fee : ℝ) : Prop :=
  ∀ (N M : ℕ) (g : Glass d (L.wire V ⊗ₒ L'.wire V)),
  ∃ k > 0, ∀ {target T δ D} (H : Chamber o target T δ D) {τ}
    (c : Fin N → Canvas l a L n H τ)
    (c' : Fin M → Canvas l a L' n H τ),
    ∃ f, WPSHOn H.openSet f ∧ ∀ z : H.Point,
      let h := H.width (pt z.1)
      ∀ {τ'} (P : Fin N → Pose (a.play l τ')) (Q : Fin M → Pose (a.play l τ')),
        (∀ i, Pose.Seen (k*h) ((c i).pose z) (P i)) →
        (∀ i, Pose.Seen (k*h) ((c' i).pose z) (Q i)) →
        |f z.1 - g.cost z.1 h ((L.sum V h P).tensor (L'.sum V h Q))| ≤
          h * (N * M * fee * g.amp)

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
