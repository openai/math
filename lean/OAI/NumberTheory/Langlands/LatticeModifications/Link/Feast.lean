module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Rent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Detailed

/-!
# Banquet law (API)

Take the sail model with calibrated forest, and the projective
bundle (yacht model) over it. Run a price trial. The law produces,
for each tied knot, a ticket with nonnegative discount. Positivity
of this discount forces a terminal node and fixes the displacement
in the safe open. On this open (even off the positivity region)
we ask for numerical readings. They refer only to the displacement
**depth** vector and the sail forest.

The total charge on these tickets dominates the desired mass times
the discount scale. All this takes place on a single refinement of
the yacht model, with the law applying to **any** detailed crop
there of the right dimension.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open _root_.CategoryTheory AG Space Wall Insertion Canteen

variable {R : Roster} {S : Shape R} {O : Layer S}
    {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    {J C I : Type} (D : Dialect J C S.Panel I)

def Dialect.quote (f : Fan S) (u : ℝ) (depth : S.Panel → ℝ)
    (x : Option S.Panel → I → ℝ) : Chime S.Panel I where
  bell v := v.elim 0 (fun j => min (2*D.D) (depth j / f.speed j / u))
  x := x

def Dialect.gross (p : S.Panel → ℝ) :=
  w.billY O h p (D.slope f.speed none) D.j

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [LinearOrder I]

structure Banquet where
  X : Model O 0
  down : X.Hoist (w.yachtModel O h)
  ticket : Knot J C D.d → Ticket X.farm

namespace Banquet
variable {w h D} (b : Banquet w h D)

def sail : b.X.Hoist (w.sailModel O h) :=
  b.down.trans (w.hoist O h)

def drop : b.X.farm.param.Touch → (w.sailModel O h).farm.param.Touch :=
  b.sail.farmMap.drop rfl

def view : b.X.space ⟶ f.yacht :=
  b.down.map ≫ w.yachtView O h

def gross (p : S.Panel → ℝ) : EPicR b.X.special.gd :=
  EPicR.pull b.down.special.gdMap (D.gross w h p)

variable [Nonempty C]

structure Ready (p : S.Panel → ℝ)
    (m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I) (u : ℝ) : Prop where
  noble : b.down.Noble
  eff (k) : VDivR.Eff (b.ticket k).D
  money (k) : RealCoeff.Rational (b.ticket k).fee
  weak (k) : (b.ticket k).net ∈ b.X.special.gd.weak
  bill (k) : (b.ticket k).net + b.X.farm.cl (b.ticket k).fee = (D.d * D.σ) • b.gross p
  pay (c : b.X.farm.Crop) : c.Detailed → c.dim = D.d →
    u * D.κ * c.gross (b.gross p) ≤ ∑ k, (b.ticket k).cash c
  safe (k) (a : b.X.farm.param.Touch) :
    0 < a.eval (b.ticket k).D →
      a.A.center (b.view.app a.x) ∉ f.yachtU.zeroSet ∧
      ∀ j, a.A.center (b.view.app a.x) ∈ (w.jib.V j).zeroSet
  reach (k) (a : b.X.farm.param.Touch) :
    0 < a.eval (b.ticket k).D → ∃ n, m.F.dim n = 0 ∧ 0 < m.reach (b.drop a) n
  read (k) (a : b.X.farm.param.Touch)
    (y : f.yachtOpen.space a.A.R)
    (eqn : b.view.app a.x = f.yachtOpen.ι.app y)
    (e : ∀ j, ((f.yachtEll j).pull f.yachtOpen.ι).Frame y)
    (nz : ∀ j, (e j).coeff ((w.jib.v j).eval y) ≠ 0) :
    let depth j := a.A.val (a.A.ι ((e j).coeff ((w.jib.v j).eval y)))
    let z := D.quote f u depth (marks m u (b.drop a))
    a.eval (b.ticket k).D = u * z.discount D k ∧
    a.eval (b.ticket k).fee = u * z.apex D k

end Banquet

class BanquetLaw (S : Shape R) : Prop where
  cook {J C I : Type}
    [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]
    [LinearOrder I] [Fintype I] [Nonempty J] [Nonempty C] [Nonempty I]
    {O : Layer S} {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)
    (sail : (w.sailModel O h).Season S.sailDim)
    (yacht : (w.yachtModel O h).Season S.dim)
    (D : Dialect J C S.Panel I)
    (l : Lace (w.sailModel O h).special.gd (Option S.Panel) I)
    (valid : l.Valid)
    (p : S.Panel → ℝ)
    (eqn : ∀ v, l.horiz v = w.billS O h p (D.slope f.speed v))
    (m : Loom (w.sailModel O h).farm (Option S.Panel) I)
    {r a} (works : m.Works l r a)
    {P u} (clean : D.Clean m.toBean P u) :
    ∃ b : Banquet w h D, b.Ready p m.toBean u

end OAI.NumberTheory.Langlands.LatticeModifications.Link
