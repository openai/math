module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReach
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs

/-! # Proper reachable systems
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
/-- Input: compatibility of pair duality with all gauges.
Here only the subquotient consequence is needed. -/
def GaugePD : Prop :=
  ∀ {A X D : SchFT ℚ} {j : A ⟶ X} {f : D ⟶ X} {d : ℕ},
    SFT.PDPair f j d → ∀ {i k : ℤ}, i+k = 2*d →
      ∀ {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
        (a : (single A).BBasis s i m) (b : (pair f).BBasis s k n),
        ((single A).gsys s i a).dual.Subquotient
          (((pair f).gsys s k b).tateTwist τ d)

/-- A subquotient of one twist of one compactly supported cohomology
of a smooth connected affine (using a good compactification). -/
def ProperReach (Y : GSys s n) : Prop :=
  ∃ (X : SNC ℚ) (d : ℕ) (i t : ℤ), Good X.U d ∧
    ∀ {D : SchFT ℚ} (f : D ⟶ X.bar), SFT.TruePair f X.j →
      ∀ {m : Type} [DecidableEq m] [Fintype m] (b : (pair f).BBasis s i m),
        Y.Subquotient (((pair f).gsys s i b).tateTwist τ t)

def ReachableProper : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (Y : GSys s n),
    IsNori s Y → ProperReach Y

end OAI.NumberTheory.Transcendence.TopAffine
