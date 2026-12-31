module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Medium
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI

/-!
# Stage lenses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
variable {S : WireSys B.R.N}

/-- Sample in a mapped tower at a level, indexed by the original level
group. This is `(L.map B' m).sample` after cases. -/
@[implicit_reducible]
def Level.forward (B' : Base) (m : Map B.R B'.R) : (L : T.Level) → Sample B'.P L.K
  | .lie q => ((Level.lie (T := T.map B' m)) q).sample
  | .full => (T.map B' m).sample

/-- Transported label in mapped level group (`l.map` after cases). -/
@[implicit_reducible]
def Level.forwardLabel (B' : Base) (m : Map B.R B'.R) {r : ℝ} {t : Tape B.P r} :
    (M : T.Level) → t.Label M.K → (t.map m B'.P).Label (M.map B' m).K
  | .lie _, l => l.map m _
  | .full, l => l.map m _

variable (L : J → T.Level)

/-- Active realization conditions for a tuple of levels, at a particular axis.
`e` is a venue for just that subsystem; in a simultaneous realization we take
the restriction. -/
structure Lens (y : J) (e : Venue (T.stages L).sys) : Prop extends e.Valid where
  horizontal {X : B.R.N} (p : (T.stages L).sys.pred X) :
    ((L y).forward e.base e.m).Core _ (e.cut p)
  equivariant (z : T.Z) {X : B.R.N} (p q : (T.stages L).sys.pred X)
      (h : T.actAt y z p.val = q.val) :
    e.cut q = ((L y).forward e.base e.m).act _ (TimeGroup.map (L y).proj z) (e.cut p)
  axis {X : B.R.N} (p : T.unary.pred X) (q : (T.stages L).sys.pred X) (h : T.axis y p = q.val) :
    e.cut q = e.m.g.sub p.val

/-- Venue restriction. -/
@[implicit_reducible]
def Active.venue (e : T.Active y) : Venue (T.stages L).sys where
  base := e.base
  m := e.m
  emb := e.emb.comp (T.stages L).incl

/-- A marked tape at a level. -/
structure Mark (M : T.Level) where
  r : ℝ
  tape : Tape B.P r
  label : tape.Label M.K
  valid : M.IsTape label

namespace Mark

variable {M : T.Level} (A : Mark M) (y : J) {w : ℝ}

abbrev wire (hw : 0 ≤ w) := tapeWire A.valid.tape hw

def test (hw : 0 ≤ w) (p : (T.prod J).pred X)
    (f : Profile M.K) (z : T.Z) : (T.prod J).pred (X ⊗ₒ A.wire hw) :=
  (T.prod J).ten.cyl (A.wire hw) (T.actAt y z p) ⊔
    (T.prod J).ten.lcyl X (T.enter y
      (A.label.kernel w (f.right (TimeGroup.map M.proj z))))

open Filter

/-- Intrinsic tape test. -/
def Leak (hw : 0 ≤ w) (p : (T.prod J).pred X)
    (q : (T.prod J).pred (X ⊗ₒ A.wire hw)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ f in Profile.thin M.K, ∀ z,
    gap q (A.test y hw p f z) ≤ A.tape.mult * f.mass * ε

/-- Stage section characterized by leakage. -/
def Reads {L : J → T.Level} {y : J} (A : Mark (L y)) (hw : 0 ≤ w)
    (p : (T.stages L).sys.pred X)
    (q : (T.stages L).sys.pred (X ⊗ₒ A.wire hw)) : Prop :=
  ∀ r : (T.stages L).sys.pred (X ⊗ₒ A.wire hw),
    r ≤ q ↔ A.Leak y hw p.val r.val

variable {L}

theorem Reads.unique {y : J} {A : Mark (L y)} {hw : 0 ≤ w}
    {p : (T.stages L).sys.pred X}
    {q q' : (T.stages L).sys.pred (X ⊗ₒ A.wire hw)}
    (hq : A.Reads hw p q) (hq' : A.Reads hw p q') :
    q = q' :=
  eq_of_forall_le_iff fun _ => (hq _).trans (hq' _).symm

end Mark

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
