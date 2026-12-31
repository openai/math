module

public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RootRate
public import OAI.NumberTheory.Langlands.AG.ECy.Clip
public import OAI.NumberTheory.Langlands.AG.Cup.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

/-!
# Rate calibration

API for the geometric degree on a screen with balanced trace. As with the underlying unmarked calibration,
degrees measure effective dimension, i.e. after subtracting overhead.

* local computation at an individual root (`root`);
* local computation on an orchard of badges (`orchard`);
* transport from raw (`raw`), including clopen variants (`mask`);
* transport through refinement (`rise`);
* continuity in trace (`probe`).

The API assumes the nominal cycle theory structures, not additional
properties. Its proof will of course depend on further prerequisites.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

class Shape.RateAPI (S : Shape R) : Prop where
  rated {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {ν} (hν : D.Balanced ν) :
    r.Rated ν (r.rate ν)
  root {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {ν} (hν : D.Balanced ν) :
    Sampling.RootRate r (D.weight ν) (r.rate ν)
  orchard {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {ν} (hν : D.Balanced ν) :
    OrchardLaw r ν (r.rate ν)
  raw {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {ν} (hν : D.Balanced ν) :
    Cup.Shift (S.rawDegree O.level) (r.rate ν) (.etale O.spBase) (ν 1)
  rises {m l : ℕ} [NeZero m] [NeZero l] (h : (m : ℕ∞) ≤ l) :
    S.RiseOp h (S.forgetOp h)
  rise {D : Setting R} {O P : Layer S} [NeZero O.level] [NeZero P.level]
    {r : Reading D O} {s : Reading D P} (ho : O.Valid) (hp : P.Valid)
    {f : P.Map O} (hf : f.Reads s r)
    {ν} (hν : D.Balanced ν) :
    Cup.Shift (r.rate ν) (s.rate ν) (f.spTether (S.forgetOp f.le)) 1
  mask {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {ν} (hν : D.Balanced ν)
    {X X' : Space R.k} {H : GD X} {H' : GD X'} {f : X ⟶ S.atlas O.level} {f' : X' ⟶ O.sp}
    (hx : Cup.Stage (S.gd O.level) H f) (hx' : Cup.Stage O.spAct.gd H' f')
    (u : X' ⟶ X) (hu : MiniEtale u) (he : f' ≫ O.spBase = u ≫ f)
    (hi : ∀ a b : X' (baseAlg R.k), u.app a = u.app b → f'.app a = f'.app b → a = b)
    {c : ℝ}
    (hw : ∀ (b : Badge S (baseAlg R.k)) x, b.low O.level = f.app x →
      ν.amount {d | ∃ a, u.app a = x ∧ f'.app a = r.lands b d} = c) :
    Cup.LocalShift (S.rawDegree O.level) (r.rate ν) H f H' f' (.etale u) c

  probe {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} {ls} {n}
    (t : Cup.Ticket O.spAct.gd (S.overhead O.level) n H f ls) (z : ECy X n) :
    ∃ g, ∀ ν, D.Balanced ν → (r.rate ν).cup.app H f ls z = ν g

  cup_label {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) (ho : O.Valid)
    {ν} (hν : D.Balanced ν)
    {X X' : Space R.k} {H : GD X} {H' : GD X'} {f : X ⟶ S.atlas O.level} {f' : X' ⟶ O.sp}
    (hx : Cup.Stage (S.gd O.level) H f) (hx' : Cup.Stage O.spAct.gd H' f')
    (u : X' ⟶ X) (s : IsPullback f' u O.spBase f) (U : H'.Map H u)
    {v : Set X'.Pt} (hv : IsClopen v) (hst : H'.Stable v) {c : ℝ}
    (hw : ∀ (b : Badge S (baseAlg R.k)) x, b.low O.level = f.app x →
      ν.amount {d | ∃ a, bpt ((ptIso _).hom ≫ ofPoint a) ∈ v ∧
        u.app a = x ∧ f'.app a = r.lands b d} = c)
    {n ls} (t : Cup.Ticket (S.gd O.level) (S.overhead O.level) n H f ls)
    (z : ECy X n) :
    (r.rate ν).cup.app H' f' (ls.map (EPicR.pull U)) (ECy.clip v (ECy.pull u z)) =
      c * (S.rawDegree O.level).cup.app H f ls z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
