module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Transverse
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs

/-! Dimension lemma expected from transverse wing slices. -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Shape

variable {R : Roster} {S : Shape R}
variable {X Y Z W : Space R.k}
variable {l : ℕ}

/-- Conclusion near the slice center: after passing to an equivalent point,
recover the dimension of the slice plus the wing parameters. Applies uniformly
on any equivariant space over the base. -/
def Room
    (P : Reframe.Raw S l X) (f : Z ⟶ X) (z : pt R.k ⟶ Z) : Prop :=
  ∃ s : Set Z.Pt, IsOpen s ∧ bpt z ∈ s ∧
    ∀ {n : ℕ∞} {Y W : Space R.k}
      (_ : Charted Y) (Q : Reframe.Raw S n Y)
      {u : Y ⟶ X} {p : W ⟶ Y} {v : W ⟶ Z},
      Q.Equivariant P u → IsPullback p v u f →
      ∀ w : W.Pt, ptMap v w ∈ s →
      ∃ a : Q.gd.arr.Pt, ptMap Q.gd.src a = ptMap p w ∧
        dimCl w + Fintype.card (S.Wing l) ≤ dimCl (ptMap Q.gd.tgt a)

/-- Transverse slices have room. -/
class RoomLaw (R : Roster) : Prop where
  earn {S : Shape R} {l : ℕ} [NeZero l] {X Z : Space R.k}
      (hx : Charted X) (hz : Charted Z)
      (P : Reframe.Raw S l X) {f : Z ⟶ X} {z : pt R.k ⟶ Z} :
    IsolatedAt (P.fan l f) (prod.lift z (S.loftOrigin l)) → Room P f z

variable [NeZero l] [RoomLaw R]

lemma Transverse.room {P : Reframe.Raw S l X}
    {f : Z ⟶ X} {g : X ⟶ S.atlas l} {z : pt R.k ⟶ Z}
    (hf : Transverse (f ≫ g) z) (hx : Charted X) (hz : Charted Z)
    (hg : P.Equivariant (S.atlasAct l) g) :
    Room P f z :=
  RoomLaw.earn hx hz P (IsolatedAt.of_comp (g := g) (by rw [hg.fan l]; exact hf))

variable {O : Layer S}

lemma Transverse.layer [NeZero O.level]
    {f : Z ⟶ O.sp} {z : pt R.k ⟶ Z}
    (hf : Transverse (f ≫ O.spBase) z) (hx : Charted O.sp) (hz : Charted Z) :
    Room O.spAct f z :=
  hf.room hx hz O.equivariant_spBase

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
