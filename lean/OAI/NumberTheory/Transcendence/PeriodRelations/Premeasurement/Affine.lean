module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineProper

/-!
# Top affine reachability

Internal targets for generic measurement. As `One/M/Affine`, but for
general fields embedding in ℂ, not just ℚ. See their Plan for ideas
of proof.

Assembly nodes: `Harvest` (for measurement), `AllReachable` and
`ReachableProper` (for Paper 3 `Marked`).

Code based closely on there, `One/M/Fam/Tame`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open Cell Groups

variable {K : Type} [Field K]

/-- The algebro-geometric input to the family construction.

`U` is the smooth affine of dimension `d=r+1` whose middle cohomology
we want to measure. It is open in `X`, with strict normal crossings
boundary (`isB`). We have a possibly larger boundary `D` with smaller
open complement `W`. A later step using `W` requires cohomological
vanishing; that is not part of `Farm`. -/
structure Farm (s : K →+* ℂ) where
  X : SchFT K
  U : X.X.Opens
  W : X.X.Opens
  r : ℕ
  n : ℕ
  D : Fin n → X.X.IdealSheafData
  isB : Finset (Fin n)
  projective : IsProjective X.π
  snc : X.π.SNC D
  dim (x : X.X) : X.π.rdim x = r+1
  lower : 2 ≤ r
  memU (x : X.X) : x ∈ U ↔ ∀ i ∈ isB, x ∉ (D i).support
  memW (x : X.X) : x ∈ W ↔ ∀ i, x ∉ (D i).support
  hyperplane :
    ∃ (ι : Type) (_ : Finite ι) (e : X.X ⟶ PSpace ι) (i : ι),
      IsClosedImmersion (Limits.prod.lift X.π e) ∧
      ∀ x, e x ∈ PSpace.chart i ↔ x ∈ U
  affine : IsAffine (X.openSub U).X
  connected : PathConnectedSpace ((X.openSub U).pt (Sp.pt s))

namespace Farm

attribute [instance] projective affine connected

variable {s : K →+* ℂ} (F : Farm s)

abbrev d := F.r+1

abbrev A := F.X.openSub F.U

lemma W_le_U : F.W ≤ F.U :=
  fun x hx => (F.memU x).mpr (fun i _ => (F.memW x).mp hx i)

instance : Smooth F.X.π := F.snc.smooth

/-- Vanishing on the auxiliary open. -/
def Vanish : Prop :=
  ∀ i : ℤ, F.r ≤ i →
    Subsingleton (Betti.cohom ℚ ((F.X.openSub F.W).pt (Sp.pt s)) i)

end Farm

/-- Every high twist of a Nori system can be realized in a farm of
odd dimension with vanishing. -/
def Harvest : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ)
    {n : Type} [DecidableEq n] [Fintype n] (Y : GSys s n),
    IsNori s Y →
      ∀ᶠ a : ℤ in Filter.atTop,
        ∃ (F : Farm s) (m : ℕ) (b : (single F.A).BBasis s F.d (Fin m)),
          Odd F.d ∧ F.Vanish ∧
          (Y.tateTwist (GSys.tate s) a).Subquotient
            (((single F.A).gsys s F.d b).tateTwist (GSys.tate s) F.r)

namespace Affine

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {s : K →+* ℂ}

local notation "τ" => GSys.tate s

/-- A smooth connected affine of pure dimension d. -/
structure Good (s : K →+* ℂ) (A : SchFT K) (d : ℤ) : Prop where
  smooth : Smooth A.π
  affine : IsAffine A.X
  connected : PathConnectedSpace (A.pt (Sp.pt s))
  dim : ∀ x, (A.π.rdim x : ℤ) = d

/-- Y is a subquotient of a specific twisted cohomology group. -/
def Inside (Y : GSys s n) (A : SchFT K) (i t : ℤ) : Prop :=
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m) (b : (single A).BBasis s i m),
    Y.Subquotient (((single A).gsys s i b).tateTwist τ t)

/-- A smooth connected affine of dimension d realizes Y in degree i with twist t. -/
def Hit (Y : GSys s n) (d i t : ℤ) : Prop :=
  ∃ A, Good s A d ∧ Inside Y A i t

/-- Reachability. -/
def Reach : RSys.Pred ⊤ (Gauge s) :=
  fun {_} _ _ Y => ∃ d i t, Hit Y d i t

/-- Every Nori system is reachable. -/
def AllReachable : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ),
  IsNori s ≤ Reach

/-- A subquotient of one twist of one compactly supported cohomology
of a smooth connected affine (using a good compactification). -/
def ProperReach (Y : GSys s n) : Prop :=
  ∃ (X : SNC K) (d : ℕ) (i t : ℤ), Good s X.U d ∧
    ∀ {D : SchFT K} (f : D ⟶ X.bar), SFT.TruePair f X.j →
      ∀ {m : Type} [DecidableEq m] [Fintype m] (b : (pair f).BBasis s i m),
        Y.Subquotient (((pair f).gsys s i b).tateTwist τ t)

/-- Every Nori system also has a proper presentation. -/
def ReachableProper : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ)
    {n : Type} [DecidableEq n] [Fintype n] (Y : GSys s n),
    IsNori s Y → ProperReach Y

end Affine

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
