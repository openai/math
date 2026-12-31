module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Ration
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Engraving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire.Knot
public import OAI.NumberTheory.Langlands.AG.Cup.Tally

/-!
# Itemized computation of pressure degree

Capsule theorem criterion.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open _root_.CategoryTheory Filter AG Space PressureRoots

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E]

namespace Roll
variable {l l' m : ℕ}
  (f : r.Flame A)
  (u : S.Panel → ℝ) (v : r.dst.Panel → ℝ)
  (V : ℝ) (ν : A.D.Trace) (col : ∀ X : A.Rig, f.On X.cell → Column X)
  (p : r.Roll A f.M B l l')

variable [NeZero l]

def Corresponds (k : S.Fits m l) (CY : ECy (r.basin k) (S.rawDim l)) : Prop :=
  ∀ [Good (S.atlas l)], ECy.eval (𝟙 _) CY =
    r.token.act (pb.isPullback ..) ((S.atlasOp l).eval (ptClass _))

section
variable {f p}

/-- Price rule on Basin: pulls to precisely sum of both chamber prices
on both-projection frames of the roll. -/
def Wake.Price {k : S.Fits m l} {k' : r.dst.Fits m l'}
    (w : p.Wake f.stamp k k') (L : EPicR (r.rod k).gd) : Prop :=
  EPicR.pull p.berth (EPicR.pull w.tab L) =
    EPicR.pull p.left (EPicR.pull (S.forgetMap (by exact_mod_cast p.one_le)) (S.widthPrice u)) +
    EPicR.pull p.right
      (EPicR.pull (r.dst.forgetMap (by exact_mod_cast p.npos)) (r.dst.widthPrice v))
end

/-- One level of calculation of `V`, at a crossing. Prices on simultaneous
special incidence (over raw; Basin) agree with both chamber prices via the literal
projections (on the port) and pull back to precisely `col.L`. Compute `V` not
only on this rig with push-cycle interpretation, but on Basin with this price
and the correspondence there. -/
structure Itemized (k : S.Fits m l) (k' : r.dst.Fits m l') : Prop where
  -- As in Vapor: push interpretation via Lens, rig degree computation
  flash : p.Flash f k k'
  wakes : Nonempty (p.Wake f.stamp k k')
  engraving (X : A.Rig) (hx : f.On X.cell) (hi : l ≤ X.O.level) :
    p.Engraving u v V ν X (col X hx)
  equivariant (X : A.Rig) (hx : f.On X.cell) (hi : l ≤ X.O.level) :
    ∃ a : X.M.Map p.spool, a.layer.e = 1 ∧ a.layer = X.O.forgetPlain hi ∧
      X.M.act.Equivariant p.spool.act a.map

  -- Basin has a raw-frame action and the exchange → Basin maps respect it
  cart : Cup.Cart (r.rod k).dryMap
  over (w : p.Wake f.stamp k k') :
    w.tab.arr ≫ (r.rod k).dryMap.arr = p.spool.special.baseMap.arr
  cover : ZarSurj p.gate

  -- Which prices on incidence? Both chamber polarizations.
  both : ∃ L, ∀ w : p.Wake f.stamp k k', w.Price u v L
  pull (X : A.Rig) (hx : f.On X.cell) (hi : l ≤ X.O.level)
      (a : X.M.Map p.spool) (ha : a.layer.e = 1)
      (w : p.Wake f.stamp k k') (L) (price : w.Price u v L) :
    EPicR.pull (w.traceMap a) L = (col X hx).L

  -- Calculation on Basin
  PQP : PerfectQP (r.basin k)
  good : Good (S.atlas l)
  cycle : ∃! CY : ECy (r.basin k) (S.rawDim l), Corresponds k CY
  ticket (L : EPicR (r.rod k).gd) :
    Cup.Ticket (S.gd l) (S.overhead l) (S.rawDim l) (r.rod k).gd (pb.snd ..)
      (List.replicate S.dim L)
  basin (X : A.Rig) (hx : f.On X.cell) (hi : l ≤ X.O.level)
      (w : p.Wake f.stamp k k') (L) (price : w.Price u v L)
      (CY : ECy (r.basin k) (S.rawDim l)) (h : Corresponds k CY) :
    V = (col X hx).σ * (ν 1 * (S.rawDegree l).cup.app (r.rod k).gd (pb.snd ..)
      (List.replicate S.dim L) CY / S.dim.factorial)
  ration (w : p.Wake f.stamp k k') : Ration w

end Roll

namespace Bonfire

variable [ChartedAPI R.k] {o : r.Spark A}
  (b : r.Bonfire o) (u : S.Panel → ℝ) (v : r.dst.Panel → ℝ)
  (V : ℝ) (ν : A.D.Trace) (col : ∀ X : A.Rig, b.f.On X.cell → Column X)

/-- Crossing volume calculation. Every positive chain jet level, sufficiently
high frame levels, both for the actual Bonfire roll and for any Fair roll.
-/
structure Itemized : Prop where
  accepted : guild.accept r A b.f.toHdr
  speed : b.f.Speed
  high (l : ℕ) : ∃ X : A.Rig, b.f.On X.cell ∧ l ≤ X.O.level
  casting : r.Match A (r.castOrd A)
  computation (m : ℕ) (hm : 0 < m) :
    ∀ᶠ l' : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
    ∃ (_ : NeZero l) (pos : 1 ≤ l') (lag : l' + 3 ≤ l) (k : S.Fits m l) (k' : r.dst.Fits m l'),
    ∀ B : Ordnance r.dst,
      -- In particular the actual exchange
      (∀ h : r.Match A B, (b.roll h pos lag).Fair b.f) ∧
      ∀ p : r.Roll A b.f.M B l l', p.Fair b.f → p.Itemized b.f u v V ν col k k'

/-- Input required for `Itemized`. -/
structure Listed : Prop where
  hot : Nonempty r.Hot
  rankOne : S.RankOne
  body : A.Body
  balance : A.D.Balanced ν
  engraving {m l l' : ℕ} [NeZero l] {B : Ordnance r.dst} (p : r.Roll A b.f.M B l l') :
    S.Fits m l → r.dst.Fits m l' → p.Fair b.f →
      ∀ (X : A.Rig) (hx : b.f.On X.cell), l ≤ X.O.level →
        p.Engraving u v V ν X (col X hx)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire
