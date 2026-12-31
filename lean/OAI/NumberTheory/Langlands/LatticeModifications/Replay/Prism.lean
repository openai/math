module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Signal

/-! # Numerical and triangular data of a record -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

/-- Primitive prism: signal in X, small cone phases to X,
kernel map into T. `K` is an **untruncated** object; the kernel
at any relevant floor will be its upper cut. -/
structure Prism (R : Route) (T : (R.X 0).Act) where
  X : (R.X 0).Act
  x : Parcel R 0 X
  K : (R.X 0).Act
  κ : K ⟶ T
  h : K ⟶ X

variable {R : Route} {T : (R.X 0).Act}

/-- The properties used for light, rank and response bounds.
* K→T has cone bounded above, giving an inclusion from the cut.
* K→X has fiber of small low tail.
-/
structure Prism.Glint (g : Prism R T) (s : Show R) (t : ℕ) (b ε : ℝ) : Prop where
  narrow : (R.Q 0).Icc (-1/32) (1/32) T
  hot : Hot s t 4 b ε g.x
  ceiling : ∃ A, ∃ f : T ⟶ A, (R.X 0).Act.tri g.κ f ∧ (R.Q 0).Low (1/32) A
  fee : ∃ J, ∃ i : J ⟶ g.K, (R.X 0).Act.tri i g.h ∧
    (R.Q 0).mass ((R.Q 0).lower (-1/1024) J) ≤ ε

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
