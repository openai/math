module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand

/-! Geometric raw pencil envelope. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] {X B : Space k}
  {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

structure StrokeSheet (G : GD B) (d : ℤ) (H : GD X) (f : X ⟶ B)
    (q : X ⟶ (ProjLine (pt k)).perfection p) : Prop where
  stage : Cup.Stage G H f
  dim : DimLE X (d+1)
  irred : IrreducibleSpace X.Pt
  invariant : H.src ≫ q = H.tgt ≫ q
  closed : ClosedImm (prod.lift f q)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space _root_.CategoryTheory Cup.Degree

variable {R : Roster}

class EnvelopeAPI (S : Shape R) : Prop where
  raw {O : Layer S} [NeZero O.level] (ho : O.Valid)
    {p : ℕ} [Fact p.Prime] [CharP R.k p] [PerfectRing R.k p]
    {X : Space R.k} {H : GD X} {f : X ⟶ O.sp}
    {q : X ⟶ (ProjLine (pt R.k)).perfection p}
    (hi : StrokeSheet O.spAct.gd (S.overhead O.level) H f q) :
    ∃ (Y T : Space R.k) (I : GD Y) (g : Y ⟶ S.atlas O.level)
      (v : Y ⟶ (ProjLine (pt R.k)).perfection p)
      (a : T ⟶ Y) (t : T ⟶ O.sp) (u : X ⟶ T),
      StrokeSheet (S.gd O.level) (S.overhead O.level) I g v ∧
      IsPullback t a O.spBase g ∧ ClosedImm u ∧ PerfectQP Y ∧
      u ≫ t = f ∧ (u ≫ a) ≫ v = q ∧
      ∀ (i) {X' : Space R.k} {k : X' ⟶ X},
        Fiber O.spAct.gd (S.overhead O.level) f (coord q i) k →
        ∃ (Y' : Space R.k) (j : Y' ⟶ Y) (b : X' ⟶ Y'),
          Fiber (S.gd O.level) (S.overhead O.level) g (coord v i) j ∧
          IsPullback b k j (u ≫ a)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
