module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Port
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.Sq.Sq

/-!
# Port laws for a frame

Here the lattice and motion assertions only; actual landing and relation recovery
separate.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections
open Filter Topology

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
variable [Serre.Available.{0}]
variable {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G))

variable {X : Clear U R}

/-- A raw cut admitting translations. -/
def Plain (K : Sb (amber U R X)) : Prop :=
  ∃ s : ∀ i, D.sub.sys.pred (X.rep i),
    (rawPlan U R).sub (amber U R X) (fun i => D.sub.incl (s i)) = K

/-- Translation relation for plain cuts (no boundedness imposed). -/
def Moved (z : I → TimeGroup G) (K K' : Sb (amber U R X)) : Prop :=
  ∃ s : ∀ i, D.sub.sys.pred (X.rep i),
    (rawPlan U R).sub (amber U R X) (fun i => D.sub.incl (s i)) = K ∧
    (rawPlan U R).sub (amber U R X) (fun i => D.sub.incl (D.action.act (z i) (s i))) = K'

open scoped Classical in
def turn (z : I → TimeGroup G) (K : Sb (amber U R X)) : Sb (amber U R X) :=
  if h : ∃ L, Moved D z K L then h.choose else K

/-- Rate regularity for moving ports. -/
structure Pace (U : UFrame I) (z : I → TimeGroup G) (r : ℝ) : Prop where
  pos : 0 < r
  lim : Tendsto (fun i => (z i).scale) U.f (𝓝 r)

variable {D} {Y : Clear U R}

/-- Graph test for a subquotient with clear graph. -/
def Port.Sat (a : Port D X) (b : Port D Y) (q : Sq X Y) : Prop :=
  let d := (a.plus b).d ((amber U R).sub q.rel)
  d = a.d ((amber U R).sub q.hi) ∧ d = a.d ((amber U R).sub q.lo) + b.d ⊤ ∧ d ≠ ⊥

/-- Graph test for two ports representing the same form via the
identity (for equal shifts). -/
def Port.Alike (a b : Port D X) : Prop :=
  a.Sat b (.refl X)

/-- The port laws in a frame. -/
structure Law (U : UFrame I) (D : R.wires.SubRightAct (TimeGroup G)) : Prop where
  moved {X : Clear U R} (z) (K L : Sb (amber U R X)) :
    Moved D z K L ↔ Plain D K ∧ turn D z K = L
  fixed {X : Clear U R} (z) {K : Sb (amber U R X)} :
    ClearCut K → Moved D z K K
  closed (X : Clear U R) : IsClosed {K : Sb (amber U R X) | Plain D K}
  rk_move {X : Clear U R} {z} {K L : Sb (amber U R X)} : Moved D z K L → rk K = rk L
  sup {X : Clear U R} {z} {K L J H : Sb (amber U R X)} :
    Moved D z K L → Moved D z J H → Moved D z (K ⊔ J) (L ⊔ H)
  inf {X : Clear U R} {z} {K L J H : Sb (amber U R X)} :
    Moved D z K L → Moved D z J H → Moved D z (K ⊓ J) (L ⊓ H)
  rect {X Y : Clear U R} {z} {K L : Sb (amber U R X)} {J H : Sb (amber U R Y)} :
    Moved D z K L → Moved D z J H →
      Moved D z (X := X ⊗ₒ Y) (K.tensor J) (L.tensor H)
  prod {X Y : Clear U R} {z} {K L : Sb (amber U R X)} {J H : Sb (amber U R Y)} :
    Moved D z K L → Moved D z J H →
      Moved D z (X := bip X Y) (K.prod J) (L.prod H)
  push {X Y : Clear U R} {z} {K L : Sb (amber U R X)} (f : Mor X Y) :
    Moved D z K L → Moved D z (((amber U R).map f).push K) (((amber U R).map f).push L)
  pull {X Y : Clear U R} {z} {K L : Sb (amber U R Y)} (f : Mor X Y) :
    Moved D z K L → Moved D z (((amber U R).map f).pull K) (((amber U R).map f).pull L)
  clear {X : Clear U R} {K : Sb (amber U R X)} : Plain D K →
    TotallyBounded (Set.range fun z => turn D z K) → ClearCut K
  unique {X : Clear U R} {a : Port D X} : a.Valid →
    ∀ (L H K : Sb (amber U R X)) (t : ℝ), L ≤ K → K ≤ H →
      Plain D L → Plain D H → a.d L ≠ ⊥ → a.d H ≠ ⊥ →
      (∀ B ∈ Set.Icc L H, K ≠ B → a.degree.net t B < a.degree.net t K) → Plain D K
  degree {X : Clear U R} {a : Port D X} : a.Valid → a.DegreeOK
  idle (X : Clear U R) : (Port.idle D X).Valid
  zero (c) : ((Port.idle D (0 : Clear U R)).reset c).Valid
  plus {X Y : Clear U R} {a : Port D X} {b : Port D Y} :
    a.Valid → b.Valid → a.c = b.c → (a.plus b).Valid
  col {X : Clear U R} {a : Port D X} : a.Valid → ∀ n, (a.col n).Valid
  tensor {X Y : Clear U R} {a : Port D X} {b : Port D Y} :
    a.Valid → b.Valid → (a.tensor b).Valid
  move {X : Clear U R} {a : Port D X} {z r} :
    a.Valid → Pace U z r → (a.move z).Valid
  move_d {X : Clear U R} {a : Port D X} {z r} :
    a.Valid → Pace U z r → ∀ K L, Moved D z K L → (a.move z).d L = r * a.d K
  sat {X Y : Clear U R} {a : Port D X} : a.Valid → ∀ q : Sq X Y,
    a.d ((amber U R).sub q.lo) ≠ ⊥ → a.d ((amber U R).sub q.hi) ≠ ⊥ →
    ∃ b : Port D Y, b.Valid ∧ b.c = a.c ∧ a.Sat b q
  move_plus {X Y : Clear U R} {a : Port D X} {b : Port D Y} {z r} :
    a.Valid → b.Valid → a.c = b.c → Pace U z r →
    ((a.plus b).move z).Alike ((a.move z).plus (b.move z))
  move_tensor {X Y : Clear U R} {a : Port D X} {b : Port D Y} {z r} :
    a.Valid → b.Valid → Pace U z r →
    ((a.tensor b).move z).Alike ((a.move z).tensor (b.move z))
  move_idle (X : Clear U R) {z r} :
    Pace U z r → ((Port.idle D X).move z).Alike (Port.idle D X)
  one_move {X : Clear U R} {a : Port D X} : a.Valid → (a.move 1).Alike a
  mul_move {X : Clear U R} {a : Port D X} {z z' r r'} :
    a.Valid → Pace U z r → Pace U z' r' →
    ((a.move z).move z').Alike (a.move (z * z'))

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
