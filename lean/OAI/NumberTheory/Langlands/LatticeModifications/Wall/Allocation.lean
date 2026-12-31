module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light

/-!
# Reading a marked family at a selected sector

`part`: scan used in a receipt, for the contribution of a coin clause.
`partMark`: branch coefficient rule for that piece.
`AllocationLaw`: each receipt picks precisely that part in its sector, with
the translating indices exactly one coset. In particular summing with
`vol(V)` counts translates programmatically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Plaques MulOpposite

namespace Eon.Valid

variable {R : Roster} [ReelBase R] {S : Shape R} {D : Setting R}
  {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I)

/-- Sector clause of a coin family. -/
abbrev part (c : Set D.D) (δ : ℤ) : Scan D (h.reed i Unit) :=
  h.light i (.one δ (flood (R.keystone q.t) c))

/-- Indices contributing to a specified marking branch. -/
def partMark {A : R.Alg} [PerfectRing A R.p]
    (c : Set D.D) (b : Badge S A) (z : h.piece i A) (d : D.Stone) : Set R.JAll :=
  { j | h.Named i (j⁻¹ • b) z ∧ op j • d ∈ D.plaques.extend c }

end Eon.Valid

namespace Lamp

class AllocationLaw (R : Roster) [ReelBase R] [Subsingleton R.I] : Prop where
  /-- (With Named.unique) there is exactly one branch named by a given marking if
  the associated marked point lies in the bounded piece (`coreSub`);
  and none otherwise. -/
  named {S : Shape R} {a q} (h : Eon.Valid q S a) (i : R.I)
    {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) :
    (∃ z, h.Named i b z) ↔ (S.coreSub a i).mem (b.pole.1 i)
  /-- No branches outside full marking visibility.
  For using this field at finite frame levels, combine with `Shape.climb`. -/
  name {S : Shape R} {a q} (h : Eon.Valid q S a) (i : R.I)
    {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (x : S.atlas ⊤ (CommAlgCat.of R.k K)) (z : h.piece i _)
    (e : (S.forget le_top).app x = (h.project i).app z) :
    ∃ b, h.Named i b z ∧ b.data = x
  /-- The actual criterion used throughout: for fixed label d and
  reference marking b, calculate the contributing indices.
  Route precisely that branch to its own sector. -/
  picked {S : Shape R} {D : Setting R} {a q} (h : Eon.Valid q S a) (i : R.I)
    {V : Subgroup R.JAll} (le : V ≤ R.keystone q.t)
    {c : Set D.D} (coin : D.plaques.Coin V (R.border a) c)
    {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (b : Badge S (CommAlgCat.of R.k K)) (d : D.Stone) (z : h.piece i _) (δ : ℤ) :
    palette.Picked ((h.part i c δ).pick b.inspector d) z () ↔
      (h.partMark i c b z d).Nonempty ∧ h.sector i (point z ⊥) = δ
  /-- Hence precisely one V-coset weight per selection. -/
  coset {S : Shape R} {D : Setting R} {a q} (h : Eon.Valid q S a) (i : R.I)
    {V : Subgroup R.JAll} (le : V ≤ R.keystone q.t)
    {c : Set D.D} (coin : D.plaques.Coin V (R.border a) c)
    {A : R.Alg} [PerfectRing A R.p] (hA : IsField A)
    (b : Badge S A) (d : D.Stone) (z : h.piece i _)
    {j} (hj : j ∈ h.partMark i c b z d) (u : R.JAll) :
    j * u ∈ h.partMark i c b z d ↔ u ∈ V

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
