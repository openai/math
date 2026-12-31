module

public import OAI.NumberTheory.Langlands.AG.Rows

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space _root_.CategoryTheory

/-- Reading normalized evaluations: in any basis, value on an integral
vertical class is the valuation of the defining section. -/
public theorem eval_at {k : Type} [CommRing k] {X : Space k} {G : GD X}
    {t : Parameter G} (a : t.Touch) (L : VLine t) :
    Nonempty (L.line.val.Frame a.x) ∧
    ∀ e : L.line.val.Frame a.x,
      let y := X.map a.A.ι a.x
      ∃ h : IsUnit (t.val y), ∃ c : a.A.K, c ≠ 0 ∧
        c • L.line.sheaf.val.map a.A.ι (y := y) rfl e.vec = (L.frame y h).vec ∧
        a.eval (RealCoeff.of L.div) = a.A.val c := by
  refine ⟨QC.Line.Frame.nonempty _ _, fun e => ?_⟩
  intro y
  have h : IsUnit (t.val y) := t.unit _ rfl a.hx
  let d := L.frame y h
  let b := e.map a.A.ι rfl
  refine ⟨h, b.coeff d.vec, (b.ratio d).ne_zero, ?_, ?_⟩
  · have p := b.coeff_smul_vec d.vec
    rw [show b.vec = _ from QC.Line.Frame.vec_map ..] at p
    exact p
  rw [Parameter.Touch.eval_of]
  exact L.height_eq _ a.hx e rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
