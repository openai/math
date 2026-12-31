module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.LevelMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# Valid active realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Realization

variable (e : T.Realization J)

/-- Tower in the target arithmetic, with the same compact group. -/
@[instance_reducible] def tower := T.map e.base e.m

instance [SecondCountableTopology T.K] : SecondCountableTopology e.tower.K :=
  inferInstanceAs (SecondCountableTopology T.K)

/-- In a valid base by strong extension. -/
class Valid : Prop where
  base : e.base.Valid
  strong : e.m.Strong
  preserves : B.Preserves e.base e.m

attribute [instance] Valid.base

/-- All-clear realization (with no active axis). -/
structure AllClear : Prop extends e.Valid where
  clear {X : B.R.N} (p : (T.prod J).pred X) : (e.F.bundle X).Clear (e.cut p)

variable [e.Valid]

theorem strong : e.m.Strong := Valid.strong
theorem preserves : B.Preserves e.base e.m := Valid.preserves

/-- Neutral functor on wires. -/
@[instance_reducible] def neutral := e.strong.neutral

/-- Neutrality of the decoded wires. -/
theorem neutral_bundle (X) : (e.F.bundle X).Neutral :=
  e.R.neutral_ofN (e.neutral X)

/-- Reading a predicate on the corresponding wire in the extension. -/
abbrev onWire (p : (T.prod J).pred X) : e.R.wires.pred (e.neutral X) :=
  e.cut p

/-- The embedding over neutrals. -/
@[instance_reducible]
def neutralEmb : (T.prod J).EmbOver e.neutral e.R.wires :=
  embToEmbOver ((castEmb (congrArg e.R.wireOver e.strong.neutral_seq.symm)).comp e.emb)

theorem neutralEmb_app (p : (T.prod J).pred X) : e.neutralEmb p = e.onWire p := rfl

end Realization

namespace Active

variable (e : T.Active y)

/-- Active realization. The active axis stays in place; all others are clear
(as will follow from equivariance). -/
class Valid : Prop extends e.toRealization.Valid where
  horizontal {X : B.R.N} (p : (T.prod J).pred X) : e.tower.D.sub.mem (e.onWire p)
  equivariant {X : B.R.N} (z : T.Z) (p : (T.prod J).pred X) :
    e.onWire (T.actAt y z p) = e.tower.D.eval z (e.onWire p)
  axis {X : B.R.N} (p : T.unary.pred X) : e.cut (T.axis y p) = e.m.g.sub p.val

variable [e.Valid]

theorem horizontal (p : (T.prod J).pred X) : e.tower.D.sub.mem (e.onWire p) :=
  Valid.horizontal _

theorem equivariant (z : T.Z) (p : (T.prod J).pred X) :
    e.onWire (T.actAt y z p) = e.tower.D.eval z (e.onWire p) :=
  Valid.equivariant ..

theorem axis (p : T.unary.pred X) : e.cut (T.axis y p) = e.m.g.sub p.val :=
  Valid.axis _

/-- Active realization restricted to fewer axes. -/
@[instance_reducible]
def reindex (f : I ↪ J) (i : I) : T.Active i :=
  ⟨e.toRealization.restrict f⟩

theorem reindex_valid (f : I ↪ J) {i : I} (hi : f i = y) : (e.reindex f i).Valid where
  base := Realization.Valid.base (e := e.toRealization)
  strong := e.strong
  preserves := e.preserves
  horizontal p := e.horizontal (T.reindex f p)
  equivariant z p := by
    change e.onWire (T.reindex f _) = _
    rw [← T.actAt_reindex, hi]
    exact e.equivariant ..
  axis p := by
    change e.cut (T.reindex f _) = _
    rw [T.reindex_axis, hi]
    exact e.axis _

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
