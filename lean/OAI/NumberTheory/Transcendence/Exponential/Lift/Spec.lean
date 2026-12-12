module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Valid
public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs

/-!
# Interface between geometry and gates

As in the circuit argument of P4, transport of positional periods gives two
simultaneous types of identities: complex (at scale) and finite (torsion).
Here we formulate just what is needed of those identities and their
Galois covariance to implement column instruction gates. This variant
takes a fixed integral excitation vector in carrier coordinates. It works
on ordinary monomials in the affine loop, using integral matrix
transport on the carrier (no rational idempotent needed at this stage).

In `NoLift`, `Seed` is the complex part (including the scale data), and
`Activates`, `Reference` and `Saves` are the finite part.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift

open Probe Drive PolyAction Arith Filter
open scoped Matrix

/-- Carrier data. The board fields `s,n,m,U,r,c` are not used in this type's
fields (changing them preserves the field types definitionally). -/
structure Seed (B : Board) where
  F : IntermediateField ℚ ℂ
  K : IntermediateField ℚ ℂ
  [nfF : NumberField F]
  [nfK : NumberField K]
  α : Scale
  β : qbar
  ι : Type
  [dec : DecidableEq ι]
  [fin : Fintype ι]
  V : Vertex F ι
  d : ℕ
  x : ι → ℤ
  M : (i : B.Island) → B.I i → Matrix (B.I i) (Mon ι d) ℤ
  ev : B.W → ℂ
  u : (i : B.Island) → B.Slot → B.I i → Mon ι d → ℂ
  β_mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ B.b, V.HasDecks False 1 c
  card_ι : Nat.card ι ≤ B.b
  card_Mon : Nat.card (Mon ι d) ≤ B.b
  d_le : d ≤ B.b
  x_le (t) : (x t).natAbs ≤ B.b
  M_le (i j a m) : |(M i j a m : ℝ)| ≤ Real.exp B.b
  ev_indep : LinearIndependent ℚ ev
  u_light (i k j m) :
    ∃ v, α.Light v ∧ α.Rep v (u i k j m) ∧ ∀ᶠ r in α.ultra, v r ∈ K
  law (i k j) :
    (α.ι (Complex.exp β)) ^ B.pos i k •
        (u i k j ᵥ* affMat d (V.P.val.map α.ι) 0) =
      (ev ᵥ* (B.T i k).map (Int.castRingHom ℂ)) ᵥ* (M i j).map (Int.castRingHom ℂ)

namespace Seed
attribute [instance] dec fin nfF nfK

variable {B : Board} (S : Seed B)

/-- Projecting the excitation column to coordinate `j` recovers a multiple,
by a common unit, of the corresponding basis vector. -/
def Activates {n : ℕ} (κ : (ZMod n)ˣ) : Prop :=
  ∀ i j, (S.M i j).map (Int.castRingHom (ZMod n)) *ᵥ
      evalVec S.d (fun t => (S.x t : ZMod n)) =
    Pi.single j (κ : ZMod n)

/-- Galois covariance of two pad directions. -/
def Rel {n : ℕ} [NeZero n] (σ : GK S.F) (τ : (ZMod n)ˣ) (i : B.Island)
    (a a' : B.I i → ZMod n) : Prop :=
  ∀ j,
    (a ᵥ* (S.M i j).map (Int.castRingHom (ZMod n))) ᵥ*
        affMat S.d (S.V.galMod n σ)⁻¹.val 0 =
      (τ : ZMod n) • (a' ᵥ* (S.M i j).map (Int.castRingHom (ZMod n)))

/-- Galois conjugation admits a masked pad often. -/
def Saves (pad : B.Pad) : Prop :=
  Often (B.s : ℝ)⁻¹ fun σ =>
    σ ∈ GK S.K ∧ ∃ h : σ ∈ GK S.F, ∃ (pad' : B.Pad) (τ : (ZMod B.n)ˣ),
      B.Masked pad' ∧ ∀ i t, S.Rel ⟨σ, h⟩ τ i (pad i t) (pad' i t)

end Seed

def NoLift : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ (S : Seed B) (κ : (ZMod B.n)ˣ), S.Activates κ →
      ∀ pad, B.Reference pad → S.Saves pad → False

end OAI.NumberTheory.Transcendence.Exponential.Lift
