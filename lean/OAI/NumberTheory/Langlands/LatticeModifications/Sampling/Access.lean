module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Accessible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Access to a moving proper residue curve

We ask through two types of points on a stable compact piece.
1. Ground field; piece dimension strictly above orbit cost at the point.
2. Arbitrary closed-valuation-ring point; piece pure of dimension cost+1.

The answer includes lifting the residue curve to some member of a
prescribed bank of étale charts locally around a place. No accessibility
assumption made here; it will be used earlier in finding suitable pieces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}

/-- Not gauge constant. -/
def Moving {K : CFF.FunctionField R.k} {T : Finset K.Places}
    (b : BG Y K T) : Prop :=
  ¬∃ (x : RootPt Y (baseAlg R.k)), ∃ a h,
    b.gen.act a h = x.map (fromBase K.Gen)

def Spacious (s : Y.gd.Pixel) {A : R.Alg} (x : RootPt Y A) : Prop :=
  (DimLE s.space (S.overhead O.level + 1) ∧ ∀ y : s.space.Pt,
    IsMin y → HasDim y (S.overhead O.level + 1)) ∨
  ∃ z : RootPt Y (baseAlg R.k), x = z.map (fromBase A) ∧
    ∃ y ∈ s.set, point z.pt ⊥ ∈ closure {y} ∧
      ∃ n : ℤ, S.overhead O.level < n ∧ HasDim y n

class AccessAPI (R : Roster) : Prop where
  compact {S : Shape R} {O : Layer S} [NeZero O.level] {Y : Special O}
    (v : O.Valid) (hy : Charted Y.space) (s : Y.gd.Pixel)
    (small : DimLE s.space (S.overhead O.level + 1)) :
    CompactSupport s
  access {S : Shape R} {O : Layer S} [NeZero O.level] {Y : Special O}
    (v : O.Valid) (hy : Charted Y.space) (s : Y.gd.Pixel) (c : CompactSupport s)
    (prop : PQPProper (s.inc ≫ Y.map))
    {D : Setting R} (r : Reading D O) (d : D.Stone)
    {A : R.Alg} [PerfectRing A R.p] (vA : VClosed A)
    (x : RootPt Y A) (event : d ∈ x.event r)
    (hx : ∀ P, point x.pt P ∈ s.set) (room : Spacious s x)
    (bank : (Z : Space R.k) → (Z ⟶ Y.space) → Prop)
    (cover : ∀ y ∈ s.set, ∃ Z f, bank Z f ∧ PQPChart f ∧ y ∈ Set.range (ptMap f)) :
    ∃ (K : CFF.FunctionField R.k) (T : Finset K.Places) (b : BG Y K T),
      T.Nonempty ∧ point b.gen.pt ⊥ ∈ s.set ∧ d ∈ b.event r ∧ Moving b ∧
      (∃ w, w ∉ T ∧ ∃ (p : K.Loc w ⟶ A), ∃ a h, x.act a h = (b.sat w).map p) ∧
      (∃ Z f, bank Z f ∧ b.main.pt ∈ Set.range f.app)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
