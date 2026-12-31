module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Steps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Unit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.ReflectMover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-! # Scalar actions on coaches -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Depot
open Filter Topology
variable {I : Type} {U : UFrame I}
variable {k : Kit l m}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}

omit [R.Ambient] in
private lemma scalar_limit (e : Diagonal a F) {A : I → R.Bundle} {C : T.Bundle}
    (c : Bridge a A C) (z) :
    c.mor c (fun i => tScalar z (A i).obj) = tScalar (F.cT.mapUnit z) C.obj := by
  let b := a.unit.tensor c
  apply (tLUnit C.obj).hom_epic.cancel.mp
  calc
    _ = b.mor c (fun i => (tLUnit _).hom ≫ₐ tScalar z (A i).obj) :=
      (congrArg (· ≫ₐ _) c.mor_tLUnit.symm).trans (b.mor_seq c c ..).symm
    _ = b.mor c (fun i => z ▷ₐ (A i).obj ≫ₐ (tLUnit _).hom) := by simp [tScalar]
    _ = _ := by
      rw [b.mor_seq b, a.unit.mor_tMap, c.mor_tLUnit,c.mor_aid,e.unit_mapUnit]
      simp [tScalar]

open ED

variable {d : Depot a k}
variable {s : Scalar R} {s' : Scalar T}
variable (r : ScalarBallot a F l m s l' m' s')
variable [RelAPI]

variable (X : d.Coach) (z : K0)

def scalar (_ : ScalarBallot a F l m s l' m' s') (X : d.Coach) (z : K0) : Lift X X :=
  .mor X X fun i => tScalar (C := m.H.C) ((wc m).mapUnit (s z)) (X.body i).obj

lemma scalar_core : (scalar r X z).core = tScalar (s' z) X.core.obj := by
  rw [← r.scalar, ← scalar_limit r.diag.some X.base]
  exact congrArg (X.base.mor X.base) (funext fun i =>
    (m.coh_twistMover ..).wire_scalar (s z) _)


lemma scalar_slot (w) {f} (hf : l.SlotOK 0 f) :
    (scalar r X z).slot w f = tScalar (s' z) (X.slot w f).obj := by
  rw [scalar,Lift.slot_mor _ _ _ _ hf, ← r.scalar, ← scalar_limit r.diag.some (X.pay w hf)]
  exact congrArg _ (funext fun i => (k.facts (hf.all_width _)).mover.wire_scalar (s z) _)

lemma scalar_plays {w} (x : On X w) :
    (scalar r X z).Plays x x (tScalar (s' z) x.tape.obj) := by
  rw [Lift.plays_iff]
  intro f hf
  rw [scalar_slot _ _ _ _ hf,tScalar_nat]

end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
