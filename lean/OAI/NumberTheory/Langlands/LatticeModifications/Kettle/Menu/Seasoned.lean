module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu
public import OAI.NumberTheory.Langlands.Serving

/-!
Juniper price compatibility needed for transferring menu income by recipe.
This does not require knowing a joint valuation appears over a menu
valuation (or vice versa); we merely compare poly readings in the Juniper
configuration.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall


open _root_.CategoryTheory Canteen

variable {R : Roster} {S : Shape R} {f : Fan S}
  {w : f.Wrap} {O : Layer S} {h : (1 : ℕ∞) ≤ O.level} {K : Type}
  {D' : Setting R.duo} {F : FieldOver R.toGround}

namespace Menu
def Seasoned (m : Menu w h K) (b : Wall.Badge S R.home)
    (g : Serving D' S.duo F K) (C : K → ℚ) : Prop :=
  ∀ {P : Layer S.duo} {X' : Farm P} {π' : X'.space ⟶ P.space} {p p'}
    (q : Juniper w.jib m.X.farm X' m.X.map π' m.view b p p'),
    P.level ≠ 0 → IsAlgClosed q.a.A.K →
    ∃ z : R.meadow S.duo.Rung q.a.A.R,
      q.a.A.center z = Axle.spot (Axle.zero S.duo) ∧
      (∀ s, (π' ≫ P.base).app q.y =
        (S.duo.forget le_top).app ((g.axle s).draw.app z)) ∧
      ∀ k,
        let t := tip (fun s => (g.axle s).poly q.a.A ⟨(X'.t.app q.y,z),q.hy⟩) k
        q.a.eval (m.ticket k).D = t.apex - t.shallow ∧
        (0 < q.a.eval (m.ticket k).D →
          t.apex - q.a.eval (m.ticket k).fee =
            C k + ∑ j, (m.factor * m.g j) * q.depth j)

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu
