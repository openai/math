module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs

/-! # Reachability by smooth connected affine cohomology, up to twist

Here specialized to ℚ, for measurement.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- A smooth connected affine of pure dimension d. -/
structure Good (A : SchFT ℚ) (d : ℤ) : Prop where
  smooth : Smooth A.π
  affine : IsAffine A.X
  connected : PathConnectedSpace (A.pt (Sp.pt s))
  dim : ∀ x, (A.π.rdim x : ℤ) = d

/-- Y is a subquotient of a specific twisted cohomology group. -/
def Inside (Y : GSys s n) (A : SchFT ℚ) (i t : ℤ) : Prop :=
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m) (b : (single A).BBasis s i m),
    Y.Subquotient (((single A).gsys s i b).tateTwist τ t)

/-- A smooth connected affine of dimension d realizes Y in degree i with twist t. -/
def Hit (Y : GSys s n) (d i t : ℤ) : Prop :=
  ∃ A, Good A d ∧ Inside Y A i t

/-- Reachability. -/
def Reach : RSys.Pred ⊤ (Gauge s) :=
  fun {_} _ _ Y => ∃ d i t, Hit Y d i t

/-- Padding surface. -/
def Padding : Prop :=
  ∃ (S W : SchFT ℚ) (D : Unit → S.X.IdealSheafData) (j : W ⟶ S),
    Good S 2 ∧ Inside 𝟙ᵣ S 2 1 ∧ S.π.SNC D ∧ IsOpenImmersion j.hom ∧
    Set.range j.hom = ((D ()).support : Set S.X)ᶜ ∧
    ∀ i : ℤ, 2 ≤ i → Subsingleton ((single W).HB (Sp.pt s) ℚ i)

/-- Every Nori system is reachable. -/
def AllReachable : Prop :=
  IsNori s ≤ Reach


end OAI.NumberTheory.Transcendence.TopAffine
