module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.Post

/-!
# Double placement visibility criterion: input data

By giving two placements of candidate frames in a common comparison space,
one can use any external mechanism for promoting *common* prefix cuts
to the core system. If this promotion is available, the prefixes are in fact
in the warm system, and an external upper cost estimate gives calibration.

Gauge upgrade uses `Upgrade`, typically available by `upgrade_warm`
and `Upgrade.image` (file `Gauge.GaugeRec`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Gauge ED ArithmeticIntersections Arith
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]

/-- Mask from a section comparison, generic iso from test width to base. -/
structure Mask (A : Diagram d R.B) (w : Width d) where
  iso : IsoA (R.gen (A w)) (R.gen (A 0))
  section_cmp :
    (∃ a : Division.Arrow w 0, R.gen.map (A.map a) = iso.hom) ∨
    (∃ a : Division.Arrow 0 w, R.gen.map (A.map a) = iso.inv)

variable [R.Coherent]

/-- Strict HN prefix via a mask. -/
def Mask.gt {A : Diagram d R.B} {w : Width d} (m : Mask A w) (t : ℝ) :
    Sb (R.gen (A 0)) :=
  m.iso.sub ((Bundle.hn (A w)).gt t)

variable {P : R.B} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (r : Label (P ⊗ₒ P) (Rotation V))
  {L M : Type} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]

abbrev BaseCuts (F : Test P d V) := Sb (R.gen (F.full 0))

/-- Placement compatibility on a pair: maps preserving left/right cylinders and edge. -/
def PlacesPair (Q : IndepPair L L M) (e : Meter M (Rotation V)) (A B : Test P d V)
    (a : RankHom (BaseCuts A) L) (b : RankHom (BaseCuts B) L) : Prop :=
  let T := (wires R).ten
  ∃ f : RankHom (Sb (R.gen (A.full 0 ⊗ₒ B.full 0))) M,
    (∀ x : (wires R).pred (A.full 0), f (T.cyl (B.full 0) x) = Q.left (a x)) ∧
    (∀ x : (wires R).pred (B.full 0), f (T.lcyl (A.full 0) x) = Q.right (b x)) ∧
    (edge24 r (A.A 0) (B.A 0)).push f = e

variable (A B : Test P d V) (a : RankHom (BaseCuts A) L) (b : RankHom (BaseCuts B) L)

/-- The two placements into L agree on frame labels and are both compatible
with a right spectator copy of the first placement. -/
structure Placement (Q : IndepPair L L M) (e : Meter M (Rotation V)) : Prop where
  top : 0 < rk (⊤ : L)
  agree : A.m.push a = B.m.push b
  first : PlacesPair r Q e A A a a
  second : PlacesPair r Q e B A b a

variable (core warm : Set L)

/-- Promotion of a common pair of prefixes on a dense set (e.g. at non-atoms).
Also asserts an external call price bound if that common prefix is warm (only
at the negative test width). -/
def Promotes : Prop :=
  ∀ x, x ≠ 0 → ∀ q, q = -2 ∨ q = 2 →
    ∃ (i : Mask A.full (theta q x)) (j : Mask B.full (theta q x)),
      Dense {t | a (i.gt t) = b (j.gt t) →
        a (i.gt t) ∈ core ∧
        (q = -2 → a (i.gt t) ∈ warm → VisibleCall A x t)}

/-- Conclusions of the double placement visibility argument: all corresponding
prefixes via masks are common, and at the tested widths are warm. -/
structure Transparent : Prop where
  common (x q) (i : Mask A.full (theta q x)) (j : Mask B.full (theta q x)) (t) :
    a (i.gt t) = b (j.gt t)
  promoted (x q) (i : Mask A.full (theta q x)) (t) : a (i.gt t) ∈ warm

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Gauge ED ArithmeticIntersections Arith MeasureTheory
open scoped Ac

variable [Division]

section

variable {R : Arith} [R.Coherent] {d : Type} [Fintype d] {P : R.B}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- Calibrated calls and prefixes. -/
structure Calibrated (F : Test P d V) : Prop where
  firm : Firm F
  gt (q x) (i : Mask F.full (theta q x)) (t) :
    i.gt t = F.m.cell {y | t < score q x y}
  slice (q x t) (E) (hE : MeasurableSet E) :
    Bundle.dPlus ((F.full.slice F.m E) (theta q x)) t =
      brank (F.full 0) * ∫ y in E, max (score q x y - t) 0 ∂F.m.law

end

/-- Splitting in some strong extension. Typically obtained by
taking an extension satisfying the hypotheses for descent. -/
def SplitsLater {R : Arith} {P : R.B} {G : Type} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (r : Label (P ⊗ₒ P) G) : Prop :=
  ∃ (S : Arith) (_ : S.Full) (m : Arith.Map R S) (_ : m.Strong)
    (Q : S.B) (i : IsoA (m.bundleAF P) Q) (u : Label Q G),
    Clear u ∧ postPair m.toTMap m.rank_eq i i r = u.edge

/-- Specialization calibration theorem. -/
class Calibration : Prop where
  visible
    {R : Arith} [R.Full]
    {d V : Type} [Fintype d]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [FiniteDimensional ℝ V] [BorelSpace V]
    {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) (Rotation V)}
    (hs : s.Valid) (hr : Edge r) (hx : SplitsLater r)
    {A B : Test P d V} (hA : Reference s r A) (hB : Partner s r B A)
    {L M : Type} [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    {a : RankHom (BaseCuts A) L} {b : RankHom (BaseCuts B) L}
    {Q : IndepPair L L M} {e : Meter M (Rotation V)}
    (hab : Placement r A B a b Q e)
    {core warm : Set L} (hp : Upgrade Q e core warm)
    (hwarm : Cells warm (A.m.push a))
    (h : Promotes A B a b core warm) :
    Transparent A B a b warm ∧ Firm A
  partner
    {R : Arith} [R.Full]
    {d d' V : Type} [Fintype d] [Fintype d']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [FiniteDimensional ℝ V] [BorelSpace V]
    {P : R.B} {s : Scalar R} {r : Label (P ⊗ₒ P) (Rotation V)}
    (hs : s.Valid) (hr : Edge r) (hx : SplitsLater r)
    {A : Test P d V} {B : Test P d' V}
    (hA : Reference s r A) (hB : Partner s r B A)
    (h : Firm A) :
    Calibrated B

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
