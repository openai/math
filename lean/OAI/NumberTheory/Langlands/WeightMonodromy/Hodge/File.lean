module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Motion
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Place
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Skins
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Frame
public import OAI.NumberTheory.Langlands.Defect

/-!
# Files

Joint arithmetic-geometric data for the Hodge archive.
In one file we use one tape (r+s blocks, pads, J experiments)
and focus on one row block i.

Here permitting abstract passive signals. Later instantiated by
a Cabinet, and we additionally require analytic carriage by `Lens.Jensen`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Sight ArithmeticGeometry.Langlands.Adic

/-- A common refinement with constraints at each edge. -/
structure Net {C : Ac} [Abel C] [Measured C] {x : C} {I K : Type}
    (L : Layout x I) (M : Layout x K) (ε : ℝ) (R : I → K → Prop) where
  E : Type
  [finite : Finite E]
  [ne : Nonempty E]
  left : E → I
  right : E → K
  edge (e : E) : R (left e) (right e)
  layout : Layout x E
  defect : layout.defect (len C) ≤ ε
  ref_left : layout.Refines (len C) L left ε
  ref_right : layout.Refines (len C) M right ε

attribute [instance] Net.finite Net.ne

variable {p : ℕ} [Fact p.Prime]
  {B : Blocks p} {s : Stage} {J : ℕ} {X : GradeSys.{0}}

def Motion.row {ε : ℝ} (m : Motion p s ε X) (i : Fin B.r) (g : Gp p) (a : m.markers) :=
  B.row i ((localPlace p).galMap g * m.label a)

/-- Helper marker families. -/
structure Helpers {ε : ℝ} (m : Motion p s ε X) (B : Blocks p) where
  batch (j : Fin B.r) : Shares.{0}
  total (j) : (batch j).total = 1
  line (j) : Line m.G m.H (batch j)
  label (j) : batch j → B.Helper j

/-- View including helpers. -/
structure Scene {ε : ℝ} (A : Signals (B.Tape s J) X)
    (m : Motion p s ε X) (h : Helpers m B) (w : PosReal) where
  P : Panel.Normal (B.Tape s J) (s.rate p)
  sparse : P.panel.Sparse
  view : View P.panel A m.lens w P.X
  fit (j) : m.lens.Fit (h.line j) w ε
  helper (j) : Layout P.X (h.batch j)
  defect (j) : (helper j).defect (len P.C) ≤ ε
  lane (j) : view.Lane (h.line j) (helper j)

/-- File. -/
structure File (A : Signals (B.Tape s J) X) (i : Fin B.r) (ε : ℝ) where
  skins : B.Skins s ε
  m : Motion p s ε X
  h : Helpers m B
  scene : Scene A m h m.W
  center (hk : s.kx = s.ky) : Scene A m h m.v
  main (g : Gp p) : Layout scene.P.X m.markers
  main_defect (g) : (main g).defect (len scene.P.C) ≤ ε
  main_lane (g) : scene.view.Lane (m.rotate g) (main g)
  lows (j : Fin B.r) : Type
  [finite : ∀ (j), Finite (lows j)]
  [ne : ∀ (j), Nonempty (lows j)]
  label (j) : lows j → B.Low j
  low (j) : Layout scene.P.X (lows j)
  low_defect (j) : (low j).defect (len scene.P.C) ≤ ε
  main_net (j g) :
    Net (low j) (main g) ε fun b a => skins.fitsMain (label j b) (m.row i g a)
  helper_net (j k) :
    Net (low j) (scene.helper k) ε fun b a => skins.fitsHelper (label j b) (h.label k a)

attribute [instance] File.finite File.ne

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
