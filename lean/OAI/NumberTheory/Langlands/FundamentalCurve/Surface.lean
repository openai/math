module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Compare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Sections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ResolutionModel

/-!
# Vertical cohomology of a product

Interface. Tape convention: `sections` has tensor
order X ⊗ T; our `Cohom.cut` has T ⊗ X. We provide a convenient version of
`cut` on wires, `wireCut`, with either order (`wireCutLeft` for T ⊗ X).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable {R : Arith}

namespace Atlas

variable (A : T.Atlas) [A.Valid]

/-- Tape interpreted in a horizontal seat. -/
@[instance_reducible] def chTape {F : TFun B.R.N R.B} (s : Seat F) : CohomTape s.H where
  T hw := s.wire (A.wire hw.le)
  rad p _ _ hu hv := s.wire.map (A.rad p hu.le hv.le)

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor]
  {T : Tower B} {A : T.Atlas} [A.Valid] {J : Type} [Finite J] {R : Arith}

variable {F : TFun B.R.N R.B} {s : Seat F}

/-- Cohomology data for the horizontal category presented by s and
the positive-width tapes of A. -/
abbrev Tower.Atlas.Cohom (A : T.Atlas) [A.Valid] (s : Seat F) :=
  _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Cohom s.i (A.chTape s)

namespace Cohom

variable (c : A.Cohom s)

def wireCutLeft {w : ℝ} (hw : 0 < w) {X} (S : Sb (F.bundle X).obj) :
    Sb (s.wire (A.wire hw.le ⊗ₒ X)) :=
  (s.wire.mul _ _).hom.push (c.cut hw ((s.ciso X).inv.push S))

def wireCut {w : ℝ} (hw : 0 < w) {X} (S : Sb (F.bundle X).obj) :
    Sb (s.wire (X ⊗ₒ A.wire hw.le)) :=
  (s.wire.map (tBraid _ _).hom).push (c.wireCutLeft hw S)

/-- Geometry data certified for `p,q`. -/
structure Geometry (p q : Nat.Primes) : Prop where
  good : c.Good Set.univ
  koszul : c.Koszul p q
  rr : c.RR
  seat : s.Good
  scales : s.wire.Scales 1
  complete : LengthComplete s.H

section
variable {M : (T.prod J).ArithModel} {s : Seat M.F}

/-- Section theorem for positive widths. -/
def ReadsSections (c : A.Cohom s) (y : J) : Prop :=
  ∀ ⦃w : ℝ⦄ (hw : 0 < w) ⦃X : B.R.N⦄ (x : (T.prod J).pred X),
    (M.bundle X).Rational (M.cut x) →
    s.cut (c.wireCut hw ((M.bundle X).sat (M.cut x))) =
      M.cut (A.sections y hw.le x)


end

/-- Comparison with a model having no extra horizontals, across a based
map. The horizontal comparison functor is `s.wire`. -/
def CompatibleNative {R₀ : Arith} {F₀ : TFun B.R.N R₀.B}
    (c₀ : A.Cohom (Seat.native F₀)) (m : BasedMap F₀ F) : Prop :=
  ∃ (h : s.wire.Scales 1) (e : TI ((Seat.native F₀).i.seq m.cT) (s.wire.seq s.i)),
    (∀ X, (e.app X).hom = (m.ciso X).hom ≫ₐ (s.ciso X).inv) ∧
      Nonempty (c₀.Comparison c s.wire h m.cT e (fun _ => .refl _) Set.univ)

end Cohom
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor]
  {T : Tower B} {A : T.Atlas} [A.Valid] {J : Type} [Finite J]

/-- Full-level arithmetic model while treating the unary case. -/
abbrev unaryVert (T : Tower B) : T.unary.ArithModel :=
  ((Level.full (T := T)).horiz false).toArithModel

/-- Unary horizontal seat: no additional horizontals. -/
abbrev unarySeat (T : Tower B) := Seat.native T.unaryVert.F

/-- Cohomology provisions at one product model, relative to a
single choice of cohomology for the unary model. -/
structure Surface (p q : Nat.Primes) (a : A.Cohom T.unarySeat)
    (M : (T.prod J).ArithModel) (y : J) : Prop where
  seat : ∃ s : Seat M.F, s.Good
  unary : ∃ m : BasedMap T.unaryVert.F M.F,
    T.unaryVert.Lifts M (T.axis y) m.toBasedTMap
  cohom : ∀ {s : Seat M.F}, s.Good → ∃ c : A.Cohom s,
    c.Geometry p q ∧ c.ReadsSections y ∧
    ∀ m : BasedMap T.unaryVert.F M.F, T.unaryVert.Lifts M (T.axis y) m.toBasedTMap →
      c.CompatibleNative a m

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
