module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.UpperHalfPlaneDistanceField
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DimerFrameRepresentation
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Theta
public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic

/-!
# Distance estimates for dimer digit states

For each scalar test, the model relates anchored states and transported
dimer states to distances over the upper half-plane. It distinguishes
reference states, transported states at controlled height, and coarse
reference bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis Schanuel Schanuel.Circuit Schanuel.CAT Schanuel.Growth Schanuel.EllipticReturn
  Schanuel.EllipticReturn.Seed Schanuel.Return Schanuel.Register Schanuel.MovingFlags Filter
open scoped UpperHalfPlane MatrixGroups Topology Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι}

abbrev dimerSeedRegister (W : ScalarTest M) : FullRegister M (Unit ⊕ Unit) :=
  pair (W.fullTest false) (W.fullTest true)

abbrev DimerRegisterLabels (M : DigitScale ι) (i : ι) := PairBus (M.width i)

abbrev relabelDimerAtDeck (d : Deck) {i : ι} (x : M.arena i (DimerRegisterLabels M i)) :=
  run (spin (M.width i) Unit (cayley d)) x

abbrev dimerOrbitPoint (h : SL(2, ℝ)) : ℍ := h • UpperHalfPlane.I

abbrev dimerFrameGerm (M : DigitScale ι) (h : ι → SL(2, ℝ)) :=
  matrixGerm M.U (fun i => Twin.mat Unit (dimerFrameRepresentation (h i)))

structure DimerDistanceModel (W : ScalarTest M) where
  distanceField (i : ι) : UpperHalfPlaneDistanceField (M.arena i (DimerRegisterLabels M i))
  level : RealGerm M.U
  anchor_sq_eq (τ : ι → ℍ) :
    (∀ᶠ i in M.U, ∃ γ : SL(2, ℤ), InTile (M.N i) (γ • τ i)) →
    M.eval (fun i => (distanceField i).D (τ i) ((M.arena i).anchor _ 1) ^ 2) = level
  transport_sq_eq_zero (d : ι → Deck) (h : ι → SL(2, ℝ)) (δ : SL(2,ℤ))
      (hs : M.SmallGL (dimerFrameGerm M h) (dimerFrameGerm M h⁻¹))
      (tile : ∀ᶠ i in M.U, InTile (M.N i) (δ • dimerOrbitPoint (h i)))
      (good : ∀ᶠ i in M.U, (δ • dimerOrbitPoint (h i)).im ≤ √√(M.r i))
      {x : StateFamily M.toScaledFamily (DimerRegisterLabels M)}
      (hx : x.Represents (push (dimerFrameGerm M h) (dimerSeedRegister W))) :
    M.eval (fun i => (distanceField i).D (d i • dimerOrbitPoint (h i)) (relabelDimerAtDeck (d i) (x i)) ^ 2) = 0
  seed_sq_le (d : ι → Deck) (τ : ι → ℍ) (δ : SL(2,ℤ))
      (tile : ∀ᶠ i in M.U, InTile (M.N i) (δ • τ i))
      {x : StateFamily M.toScaledFamily (DimerRegisterLabels M)}
      (hx : x.Represents (dimerSeedRegister W)) :
    M.eval (fun i => (distanceField i).D (d i • τ i) (relabelDimerAtDeck (d i) (x i)) ^ 2) ≤ 1000000

/-- Existence of the distance models with the stated uniform estimates. -/
def HasDimerDistanceModels : Prop :=
  ∀ {ι : Type} [StateSpace.Facts] (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    ∀ W : ScalarTest M, Nonempty (DimerDistanceModel W)
