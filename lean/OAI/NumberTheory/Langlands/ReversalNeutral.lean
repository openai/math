module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-!
# Reversal of neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

namespace FullSub

variable {C D : Ac} (P : FullSub C) (Q : FullSub D)

@[instance_reducible]
def restrictContra (F : Contra C D) (h : ∀ X : P.cat, Q.mem (F (P.incl X))) :
    Contra P.cat Q.cat where
  obj X := ⟨_, h X⟩
  map f := F.map (P.incl.map f)
  map_aid X := F.map_aid (P.incl X)
  map_seq f g := F.map_seq (P.incl.map f) (P.incl.map g)
  map_add f g := F.map_add (P.incl.map f) (P.incl.map g)

def restrictAntiUnit {F : Contra C D} {G : Contra D C} (u : AntiUnit F G)
    (h : ∀ X : P.cat, Q.mem (F (P.incl X))) (k : ∀ X : Q.cat, P.mem (G (Q.incl X))) :
    AntiUnit (P.restrictContra Q F h) (Q.restrictContra P G k) where
  app X := P.liftIso (u.app (P.incl X))
  natural f := u.natural (P.incl.map f)

@[instance_reducible]
def restrictAnti (e : AntiEquivA C D)
    (h : ∀ X : P.cat, Q.mem (e.f (P.incl X))) (k : ∀ X : Q.cat, P.mem (e.g (Q.incl X))) :
    AntiEquivA P.cat Q.cat :=
  ⟨_, _, P.restrictAntiUnit Q e.fg h k, Q.restrictAntiUnit P e.gf k h,
    fun X => e.tri (P.incl X), fun X => e.cotri (Q.incl X)⟩

def restrictContraT [Tensor C] [Tensor D] [P.MulClosed] [P.UnitClosed]
    [Q.MulClosed] [Q.UnitClosed] {F : Contra C D} (t : F.Monoidal)
    (h : ∀ X : P.cat, Q.mem (F (P.incl X))) : (P.restrictContra Q F h).Monoidal where
  mul X Y := Q.liftIso (t.mul (P.incl X) (P.incl Y))
  unit := Q.liftIso t.unit
  mul_nat f g := t.mul_nat (P.incl.map f) (P.incl.map g)
  assoc X Y Z := t.assoc (P.incl X) (P.incl Y) (P.incl Z)
  braid X Y := t.braid (P.incl X) (P.incl Y)
  lunit X := t.lunit (P.incl X)
  runit X := t.runit (P.incl X)

end FullSub

namespace ArithmeticIntersections.Arith.Reversal

variable {R S : Arith} (r : Reversal R S)

theorem neutral {A : R.Bundle} (h : A.Neutral) : (r.bundle A).Neutral := by
  refine ⟨by rw [deg_bundle, h.deg, neg_zero], ?_⟩
  intro Y
  obtain ⟨X, rfl⟩ := r.cut_surjective (P := A.gen) Y
  rw [d_cut, h.deg]
  simpa using h.nonpos X

theorem neutral_bundle {A : R.Bundle} : (r.bundle A).Neutral ↔ A.Neutral :=
  ⟨fun h => (r.symm.neutral h).of_iso (r.bounceBundle A), r.neutral⟩

include r in
theorem neutralTensor [NeutralTensor R] : NeutralTensor S where
  unit := (r.neutral NeutralTensor.unit).of_iso r.unitBundle
  tensor {A B} h k :=
    r.symm.neutral_bundle.mp
      (((r.symm.neutral h).tensor (r.symm.neutral k)).of_iso (r.symm.mulBundle A B).symm)

@[instance_reducible] def nAnti : AntiEquivA R.N S.N :=
  R.nSub.restrictAnti S.nSub r.bAnti
    (fun X => r.neutral (R.neutral_ofN X))
    (fun X => r.symm.neutral (S.neutral_ofN X))

@[instance_reducible] def ngAnti : AntiEquivA R.NG S.NG :=
  R.ngSub.restrictAnti S.ngSub r.gbAnti
    (fun X => r.neutral (R.neutral_ofNG X))
    (fun X => r.symm.neutral (S.neutral_ofNG X))

theorem len_nAnti (X : R.N) : len S.N (r.nAnti.f X) = len R.N X :=
  r.rank (R.nGen X)

variable [NeutralTensor R] [NeutralTensor S]

def nt : r.nAnti.f.Monoidal :=
  R.nSub.restrictContraT S.nSub r.bt _

def ngt : r.ngAnti.f.Monoidal :=
  R.ngSub.restrictContraT S.ngSub r.gbt _

theorem n_respects : r.nAnti.fg.Respects r.nt r.symm.nt :=
  ⟨r.b_respects.unit, fun X Y => r.b_respects.mul (R.nIncl X) (R.nIncl Y)⟩

theorem ng_respects : r.ngAnti.fg.Respects r.ngt r.symm.ngt :=
  ⟨r.gb_respects.unit, fun X Y => r.gb_respects.mul (R.ngIncl X) (R.ngIncl Y)⟩

end ArithmeticIntersections.Arith.Reversal

end OAI.NumberTheory.Langlands
