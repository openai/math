module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Country

/-!
# Hypotheses on visibility tariffs

These definitions specify inputs of the two math lemmas for visibility.
Cf. `Country` for geometry and `Desk` for arithmetic.
* `Tariff.Pair`: payable occupation rectangles; a specified two-variable
  sufficiency relation.
* `Tariff.Falls` and `Sweeps`: monotonicity and a pressure consequence.
* `Stencil`, `Backs`, `Detects`: a contact charge can be detected using
  simpler tests (typically backed and detected at *different* widths).
* `GateReady`: assumptions on an input width in order to have injectivity
  estimates through the gate using fixed satellite stock.
* `LiftReady`: similarly for the lift through the peak endpoint using
  fixed horizontal increment and satellite stock. `LiftSeed` is fixed
  before the input width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Filter

variable {Z M I : Type} {d : Desk I}

/-- Countably many offers (fees `fee`, `sat`, with shift `d`). -/
structure Stencil (Z : Type) where
  fee : ℕ → Fee Z
  sat : ℕ → Fee Z
  d : ℕ → ℝ

namespace Stencil

variable (s : Stencil Z)

structure Admissible (safe : Fee Z → Prop) : Prop where
  fee (n) : Fair (s.fee n)
  sat (n) : Fair (s.sat n)
  safe (n) : s.sat n = 0 ∨ safe (s.sat n)
  nonneg (n) : 0 ≤ s.d n

def test (extra : Fee Z) (n : ℕ) :=
  Tariff.toll (extra + s.fee n) (s.sat n)

end Stencil
namespace Tariff

variable {X Y T : Cord d}

structure Root (p : Tariff Z X) (g : Country Z M) (x : ℝ) : Prop extends p.Good where
  pos : 0 < x
  weighs : X.Weighs (g.gross x)
  price {f c} : Fair f → g.earns x f c →
    X.loss ⊤ (p.pay f) = d.bill c

structure Satellite (q : Tariff Z Y) (g : Country Z M) (y : ℝ) : Prop extends q.Root g y where
  covers {f h} : Fair f → Fair h → g.covers f h → Y.Below (q.pay f) (q.pay h)

structure Pair (p : Tariff Z X) (q : Tariff Z Y) (r : Tariff (Z × Z) (X*Y)) (g : Country Z M) :
    Prop extends r.Good where
  rectangle : p.Equalizes q r
  dominates {f h} : Fair f → Fair h → g.sufficient f h →
    (X*Y).Below (r.pay f) (r.pay h)

variable (r : Tariff (Z × Z) T)

def lane (h : Fee Z) := r.pay (fun z => h z.1)

def Backs (s : Stencil Z) (target : Fee (Z × Z)) : Prop :=
  ∀ n, T.Below (T.delay (s.d n) (r.pay target)) (r.pay (s.test 0 n))

def Detects (s : Stencil Z) (extra : Fee Z) (target : Fee (Z × Z)) : Prop :=
  ∀ B, (∀ n, T.Below (T.delay (s.d n) B) (r.pay (s.test extra n))) →
    T.Below B (r.pay target)

variable (g : Country Z M)

abbrev flag (h : Fee Z) (c : M) (u t : ℝ) := r.pay (g.flag h c u t)
abbrev mask (c : M) (u t : ℝ) := r.pay (g.mark c u t)

/-- Charged monotonicity through depths at fixed aperture up to `J`. -/
def Falls (h : Fee Z) (J : ℝ) : Prop :=
  ∀ (c) {u t D : ℝ}, 0 < u → u ≤ J → 0 < t → t ≤ D →
    T.Below (r.flag g h c u D) (r.flag g h c u t)

/--
The pressure consequence used to jump from a higher aperture to a lower
one at greater depth. Only summed losses on fine partitions are needed.
-/
def Sweeps [GeneralizedBooleanAlgebra M] (h : Fee Z) (J : ℝ) : Prop :=
  ∀ {u a t D : ℝ}, 0 < u → u < a → a ≤ J → 0 < t → t ≤ D →
    ∀ Ω : M, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ π : Finpartition Ω in atBot,
        ∑ c ∈ π.parts, T.loss (r.flag g h c a t)
          (r.flag g h c u D ⊔ T.delay ((a-u)*t) (r.lane h)) ≤ d.bill ε

end Tariff

/-- Gate assumptions for the horizontal input. -/
structure GateReady (g : Country Z M) (a x : ℝ) {X Y : Cord d} (p : Tariff Z X)
    (q : Tariff Z Y) (r : Tariff (Z × Z) (X*Y)) : Prop where
  root : p.Root g x
  pair : p.Pair q r g
  falls {h} : Fair h → g.paid x h → r.Falls g h a

/--
Lift data fixed before the horizontal input. The actual satellite is `Y`.
`Ym` is the one available at the increment's marker (i.e., genuine pair
tariff with `V`). `a` is the aperture at the endpoint where pulse is to
land, `W` is the charge increment above that endpoint (width of window),
and `T` the depth.
-/
structure LiftSeed (Z M : Type) (d : Desk I) where
  a : ℝ
  T : ℝ
  W : ℝ
  y : ℝ
  v : ℝ
  Y : Cord d
  V : Cord d
  Ym : Cord d
  sat : Tariff Z Y
  inc : Tariff Z V
  alt : Tariff Z Ym
  trial : Tariff (Z × Z) (V*Ym)
  safe : Fee Z → Prop
  pilot : M → Stencil Z

variable [GeneralizedBooleanAlgebra M]

namespace LiftSeed
variable (l : LiftSeed Z M d)

def J := l.a + l.W/l.T

def Admits (g : Country Z M) (h : Fee Z) : Prop := Fair h ∧ g.paid (l.v/2) h

structure Valid (g : Country Z M) (K : ℝ) : Prop where
  a_pos : 0 < l.a
  T_pos : 0 < l.T
  W_pos : 0 < l.W
  v_room : K*l.a ≤ l.v
  y_room : K*l.a ≤ l.y
  y : l.sat.Satellite g l.y
  inc : l.inc.Good
  v : l.V.Weighs (g.gross l.v)
  alt : l.alt.Good
  ym : l.Ym.Weighs (g.gross l.y)
  safe {f} : Fair f → g.paid l.y f → l.safe f
  switches : l.inc.Switches l.sat l.alt l.safe
  trial : l.trial.Good
  rectangle : l.inc.Equalizes l.alt l.trial
  falls {h} : l.Admits g h → l.trial.Falls g h l.a
  sweeps {h} : l.Admits g h → l.trial.Sweeps g h l.a
  admissible (c) : (l.pilot c).Admissible l.safe
  backs (c) : l.trial.Backs (l.pilot c) (g.mark c l.a l.T)

end LiftSeed

/--
A fixed input (`p`) and multiplication (`m`) through a thickened output
(`t`), ultimately coupled to the satellite. No assumptions comparing
different such data (e.g. different widths).
-/
structure LiftReady (g : Country Z M) (l : LiftSeed Z M d)
    {X R : Cord d} (x : ℝ) (p : Tariff Z X) (t : Tariff Z R)
    (r : Tariff (Z × Z) (R*l.Y)) (m : (X*l.V).Arr R) : Prop where
  root : p.Root g x
  thick : t.Good
  weighs : R.Weighs (g.gross (x+l.v))
  par : X.unit =ᶠ[d.U.f] R.unit
  blend : p.Blends l.inc t m
  wins {f h} : Fair f → g.paid x f → g.Shifted (l.v/2) h →
    p.Wins l.inc t m f h
  pair : t.Pair l.sat r g
  falls : r.Falls g 0 l.J
  falls_paid {f h} : Fair f → g.paid x f → l.Admits g h → r.Falls g (f+h) l.a
  sweeps : r.Sweeps g 0 l.J
  detects (c) : r.Detects (l.pilot c) 0 (g.mark c l.a l.T)
  deep : ∃ ν : Filter ℝ, ν.NeBot ∧ ν ≤ atTop ∧
    ∀ (f h) (u : ℝ), Fair f → g.paid x f → l.Admits g h → 0 < u → u < l.a →
      ∀ᶠ N in ν, ∀ c, ∃ s : Stencil Z, s.Admissible l.safe ∧
        l.trial.Backs s (g.flag h c u N) ∧
        r.Detects s f (g.flag (f+h) c u N)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
