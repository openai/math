module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Detailed

/-!
Central half of the transfer. A menu is essentially a banquet, retaining
only the final tickets and their net revenue guarantees. It will pair
against servings (tips built from joint axle heights). Units:
* Menu entries are wet money **divided** by Era depth. Likewise κ.
* Downstream physical prices always include that depth factor.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall


open _root_.CategoryTheory Canteen

variable {R : Roster} {S : Shape R} {f : Fan S}
variable (w : f.Wrap) {O : Layer S} (h : (1 : ℕ∞) ≤ O.level)

structure Menu (K : Type) where
  X : Model O 0
  down : X.Hoist (w.yachtModel O h)
  ticket : K → Ticket X.farm
  p : S.Panel → ℝ
  g : S.Panel → ℝ
  j : ℝ
  factor : ℝ
  κ : ℝ

namespace Menu
variable {w h} {K I : Type} (m : Menu w h K)

def target (d : f.Dial) := d.V m.p m.g m.j

def gross : EPicR m.X.special.gd :=
  EPicR.pull m.down.special.gdMap (w.billY O h m.p m.g m.j)

def view : m.X.space ⟶ f.yacht :=
  m.down.map ≫ w.yachtView O h

structure Prepared [Fintype K] (b : I → Wall.Badge S R.home) : Prop where
  noble : m.down.Noble
  fits (k) : (m.ticket k).Fits m.X.map b
  weak (k) : (m.ticket k).net ∈ m.X.special.gd.weak
  bill (k) : (m.ticket k).net + m.X.farm.cl (m.ticket k).fee = m.factor • m.gross
  rational (i) : ∃ a : ℚ, 0 ≤ a ∧ (a : ℝ) = m.factor * m.g i
  pay (C : m.X.farm.Crop) : C.Detailed → C.dim = S.dim + S.dim →
    m.κ * C.gross m.gross ≤ ∑ k, (m.ticket k).cash C
  safe (k) (a : m.X.farm.param.Touch) :
    0 < a.eval (m.ticket k).D →
      a.A.center (m.view.app a.x) ∉ f.yachtU.zeroSet ∧
        ∀ j, a.A.center (m.view.app a.x) ∈ (w.jib.V j).zeroSet

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu
