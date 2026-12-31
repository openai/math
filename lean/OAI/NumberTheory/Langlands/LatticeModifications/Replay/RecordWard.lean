module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame
public import OAI.NumberTheory.Langlands.Recording.Read
public import OAI.NumberTheory.Langlands.Recording.RoomParity
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
public import Mathlib.Analysis.Real.Sqrt

/-! # Polarizing a frame into cheap signs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

variable {E D : Ac.{0}} {I J : Type} [Fintype J]

namespace Frame

/-- Binary relation for a pair of lists of signs. -/
def rel [Abel E] {T : E} (F : Frame T J)
    {K L : Type} [Fintype K] [Fintype L] (s : K → J → Bool) (t : L → J → Bool) : Sb (bip T T) :=
  let k : Mor (bip F.Z F.Z) _ :=
    (∑ i, bip.fst ≫ₐ F.h ≫ₐ F.sign (s i)) + ∑ i, bip.snd ≫ₐ F.h ≫ₐ F.sign (t i)
  (bip.lift (bip.fst ≫ₐ F.z) (bip.snd ≫ₐ F.z)).push k.ker

end Frame

/-- Can get PP tests on requests of bounded number of signs;
signs depend on left position. -/
def Requests [Tensor D] [Abel D] [Measured D] {A : Room I D}
    (F : (i j : I) → Frame (A.pair i j) J)
    (H : Set (J → Bool)) (n : ℕ) (η : ℝ) (N k : ℕ) : Prop :=
  ∀ {K L : Type} [Fintype K] [Fintype L],
    Fintype.card K ≤ n → Fintype.card L ≤ n →
    ∀ s : I → K → H, ∀ t : I → L → H,
      A.DyTest (fun i j => (F i j).rel (fun a => s i a) (fun a => t i a)) η N k


def PolarOrder [Abel E] {T : E} [LinearOrder J] (F : Frame T J)
    (H : Set (J → Bool)) (r : Length E ℝ) (M ε : ℝ) (n : ℕ) (η : ℝ) (N : ℕ) (w : ℝ) : Prop :=
  ∀ {P : Layers T (Label J)} {cost : ℝ}, 0 ≤ cost → F.Trim P r cost →
    ∀ {I : Type} [Finite I]
      {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
      [QLinear D] [Flex D] {A : Room I D} {m : Motion I D} {δ L : ℝ} {k : ℕ},
    0 ≤ δ → (k + 1 : ℝ) * δ ≤ w → 0 ≤ L → L ≤ M → m.Good L δ → A.Pos →
    ∀ G : I → I → AF E D, (∀ i j, (G i j).Exact) → (∀ i j V, len D (G i j V) = r V) →
    ∀ u : (i j : I) → IsoA (G i j T) (A.pair i j),
    Requests (fun i j => F.on (G i j) (u i j)) H n η N k →
    ∃ b : A.Boost, b.extra.Pos ∧
      Room.CheapLeft (b.pairs fun i j => (P.map (G i j)).move (u i j)) m
        (ε + 100 * L * √cost)

/-- Uniform request parameters decompose as:
* M: support budget upper bound and budget on raw X.
* ε: desired accuracy.
* n, η: then number of signs per request, test accuracy.
* N: then PP size bound.
* w: then bound on (#selector bits+1)*(Motion bit cost).
-/
def Ward : Prop :=
  ∀ M ε : ℝ, 0 ≤ M → 0 < ε → ∃ n : ℕ, ∃ η > 0, ∀ N : ℕ, ∃ w > 0,
    ∀ {E : Ac.{0}} [Abel E] {J : Type} [Fintype J] {T : E}
      {F : Frame T J} {H : Set (J → Bool)} {r : Length E ℝ},
      F.Valid → IsCode H → (fun _ => true) ∈ H → 0 < r T → r F.X ≤ M * r T →
      ∃ _ : LinearOrder J, PolarOrder F H r M ε n η N w

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
