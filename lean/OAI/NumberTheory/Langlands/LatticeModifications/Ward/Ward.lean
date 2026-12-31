module

public import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-!
# Rank bounds at a stage (`force:tail`, Paper 4)

`Ward` records the polarization, charge table and the readings of
vertical fees as offers on a surface. We multiply charges by `σ`
(in particular, `σ` may absorb a factorial depending on crop units).

Paired with the numerical saturation law (`Surface.Shelf`),
the tail bound upgrades to energy equality. Localization to
unions of components is additional and is not required to state
that equality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S}

structure Ward (M : Farm O) (X : Type*) where
  C : M.Crop
  depth : ℝ
  L : EPicR M.special.gd
  σ : ℝ
  fee : VDivR M.param → X → ℝ

namespace Ward

noncomputable section
variable {M : Farm O} {X : Type*} (w : Ward M X)

def polar (d : VDivR M.param) := w.L - M.cl d

/-- Mass of rows where the first fee exceeds the second. -/
def bill (J : EPicR M.special.gd) (d e : VDivR M.param) : ℝ :=
  w.σ * ∑ i, if (w.C.row i).eval e < (w.C.row i).eval d then w.C.load J i else 0

variable [TopologicalSpace X]
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  (P : Surface X A) (D : Set X)

def tab (d : VDivR M.param) := P.env D (w.fee d)


/-- Fee compatibility on D. -/
structure Ready : Prop where
  honest : w.C.Honest
  depth_pos : 0 < w.depth
  nonneg : 0 ≤ w.σ
  soft (d) : Soft D (w.fee d)
  add (d e) : ∀ x ∈ D, w.fee (d+e) x = w.fee d x + w.fee e x
  smul (t : ℝ) (d) : ∀ x ∈ D, w.fee (t • d) x = t * w.fee d x
  scalar : ∀ x ∈ D, w.fee (VDivR.scalar _) x = w.depth
  effective {d} : VDivR.Effective d → ∀ x ∈ D, 0 ≤ w.fee d x

/-- The rank bound, allowing a dominant charge. In particular one may
take J equal to the actual polarization at d when the latter is weak. -/
structure Upper : Prop extends w.Ready D where
  rich : P.Rich D
  tail (d e) {J} : J ∈ M.special.gd.weak → J - w.polar d ∈ M.special.gd.weak →
    TailLE (w.tab P D d) (w.tab P D e) (w.bill J d e)

/-- Rank bound localized to components on which d > e. -/
def Local : Prop :=
  ∀ d e {J}, (∀ i, (w.C.row i).eval e < (w.C.row i).eval d →
    Farm.Mild (w.C.row i) J ∧ Farm.Mild (w.C.row i) (J - w.polar d)) →
    TailLE (w.tab P D d) (w.tab P D e) (w.bill J d e)

structure Full : Prop extends w.Upper P D where
  shelf : P.Shelf D (w.σ * w.C.gross w.L)
  weak : w.L ∈ M.special.gd.weak

end
end Ward
end OAI.NumberTheory.Langlands.LatticeModifications
