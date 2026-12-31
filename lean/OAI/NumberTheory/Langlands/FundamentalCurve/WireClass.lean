module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Choosing starting neutrals

Paper 2 fc:orb:points allows restricting the set of starting neutrals, still using
*all* horizontal cuts on the chosen wires. As there, we take the wire class replete
and closed under clear intervals (and for the key structure results, assume also that
it contains all widths of a witness tape).

This file defines `W : WireClass R`, the default being `.all`.
Then `W.N` is analogous to `R.N` (neutral category). For `W = .all` these two are
definitionally equal with all instances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- A choice of wires (starting neutrals). -/
structure WireClass (R : Arith) where
  OK : R.Bundle → Prop
  neutral {A} : OK A → A.Neutral
  zero : OK 0
  add {A B} : OK A → OK B → OK (A.bip B)
  unit : OK (tUnit R.B)
  tensor {A B} : OK A → OK B → OK (A.tensor B)
  sub {A B} : OK B → A.Neutral → ∀ {f : Mor A.obj B.obj}, f.Monic → OK A
  quot {A B} : OK A → B.Neutral → ∀ {f : Mor A.obj B.obj}, f.Epic → OK B

namespace WireClass

open CategoryTheory.Langlands

variable {R : Arith}

/-- All wires. -/
@[instance_reducible] def all [R.NeutralTensor] : WireClass R where
  OK A := A.Neutral
  neutral := id
  zero := Bundle.Neutral.zero R
  add := Bundle.Neutral.bip
  unit := NeutralTensor.unit
  tensor := Bundle.Neutral.tensor
  sub _ h _ _ := h
  quot _ h _ _ := h

variable (W : WireClass R)

@[instance_reducible] def fullSub : FullSub R.B where
  mem := W.OK
  zero := W.zero
  add := W.add

instance : W.fullSub.MulClosed := ⟨W.tensor⟩
instance : W.fullSub.UnitClosed := ⟨W.unit⟩

/-- The starting neutrals as a tensor category. -/
@[instance_reducible] def N := W.fullSub.cat

instance : Tensor W.N := inferInstanceAs (Tensor W.fullSub.cat)
instance : QLinear W.N := inferInstanceAs (QLinear W.fullSub.cat)

/-- Inclusion in all bundles. -/
@[instance_reducible] def incl : TFun W.N R.B := W.fullSub.inclT

@[instance_reducible] def ofN (X : W.N) : R.Bundle := X.1

theorem ok_ofN (X : W.N) : W.OK (W.ofN X) := X.2

theorem neutral_ofN (X : W.N) : (W.ofN X).Neutral := W.neutral (W.ok_ofN X)

variable {W} in
@[instance_reducible] def OK.inN {A} (h : W.OK A) : W.N := ⟨A,h⟩

/-- Inclusion in all neutrals. -/
@[instance_reducible] def toN : AF W.N R.N :=
  R.nSub.lift W.incl.toAF W.neutral_ofN

@[instance_reducible] def toNT [R.NeutralTensor] : TFun W.N R.N :=
  R.nSub.liftT W.incl W.neutral_ofN

theorem faithful : W.toN.Faithful := fun _ _ _ _ h => h

theorem full : W.toN.Full := fun _ _ f => ⟨f,rfl⟩

@[instance_reducible] def obj : AF W.N R.C := W.toN.seq R.nObj

def model : ModelA W.N where
  El X := El (W.toN X)
  act f := Abel.model.act (W.toN.map f)
  act_aid {X} := Abel.model.act_aid (X := W.toN X)
  act_seq f g := Abel.model.act_seq (W.toN.map f) (W.toN.map g)
  act_add f g := Abel.model.act_add (W.toN.map f) (W.toN.map g)

instance : Abel W.N where
  model := W.model
  good := {
    faithful := fun f g => Abel.good.faithful (W.toN.map f) (W.toN.map g)
    hasKer := fun {X _} f => by
      let g := W.toN.map f
      have h : W.OK (R.ofN g.ker.obj) :=
        W.sub (W.ok_ofN X) (R.neutral_ofN _) (f := R.nObj.map g.ker.incl) g.ker.incl_monic
      exact ⟨h.inN, g.ker.incl, g.ker.incl_monic, g.exact_ker⟩
    hasCoker := fun {_ Y} f => by
      let g := W.toN.map f
      have h : W.OK (R.ofN g.range.quot) :=
        W.quot (W.ok_ofN Y) (R.neutral_ofN _) (f := R.nObj.map g.range.proj) g.range.proj_epic
      exact ⟨h.inN, g.range.proj, g.range.proj_epic, g.exact_range⟩
    reflects := fun f => Abel.good.reflects (W.toN.map f)
  }

theorem exact : W.toN.Exact := fun _ _ _ _ _ h => ⟨h.monic, h.exact, h.epic⟩

instance : Measured W.N where
  len := {
    toFun X := len R.N (W.toN X)
    zero := (len _).zero
    nonneg _ := (len _).nonneg _
    add h := (len _).add (W.exact h)
  }
  faithful _ h := W.faithful.of_map_isZero ((len_faithful _) _ h)

variable [R.NeutralTensor]

instance : TensorMeasured W.N where
  len_tObj X Y := len_tObj (W.toN X) (W.toN Y)
  len_tUnit' := len_tUnit R.N
  tLeft_exact X :=
    AF.Exact.of_seq (W.exact.seq (TensorExact.tLeft_exact (W.toN X))) W.faithful
  tRight_exact X :=
    AF.Exact.of_seq (W.exact.seq (TensorExact.tRight_exact (W.toN X))) W.faithful

example : (all : WireClass R).incl = R.nInclT := rfl
example : (inferInstance : Abel (all : WireClass R).N) = (inferInstance : Abel R.N) := rfl
example : (inferInstance : Measured (all : WireClass R).N) = (inferInstance : Measured R.N) := rfl

end WireClass

end OAI.NumberTheory.Langlands.FundamentalCurve
