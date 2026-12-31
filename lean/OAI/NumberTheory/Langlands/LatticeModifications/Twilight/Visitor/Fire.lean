module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Parlor
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Knurl
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Debit

/-!
# Matin observations; visitor rotation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dawnfold Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]
  [LevelPolicy T.K]
variable {a : Watch W T}

namespace Visitor

open Slot
variable [W.B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat]

def Fire [VelocityKit.{0}] (v : Visitor W T) (r : v.Tape) : Prop :=
  ∀ s, ∃ R d, Slot.Supply.{0} R v.l s ∧ R.admits v.d.o.vox d ∧
    (Bolt.knurl (level W T)).Warm v.d.o.cast r.F r.still d

variable {v : Visitor W T} {r : v.Tape}

omit [W.B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagFlat] in
private lemma offset (h : v.Plays a r) (k : ℤ) :
    v.z⁻¹ * r.F ^ k * v.z = v.d.donor.F ^ k := by
  rw [h.F, conj_zpow]
  rw [←mul_assoc, ←mul_assoc, inv_mul_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one]

lemma Plays.warm (h : v.Plays a r) (hv : a.Virtues) :
    (Bolt.knurl (level W T)).Warm v.d.o.cast r.F r.still
      (diary (a.sheet v.d.donor).cantata) := by
  intro X x
  let L := level W T
  have hi := yoke.matin_fold (hv.bravo _).chorus L v.d.small (L.act (fun _ => v.z) x)
  refine (congrArg (Matin (V := v.d.o.cast X) _) ?_).mp hi
  funext k
  have hf := yoke.fold_act L (fun _ => v.z) (r.F ^ k) x
  rw [offset h] at hf
  rw [hf]
  exact (h.still _).symm

variable [VelocityKit.{0}] [W.toAtrium.Physical] [HaveTrajectory] [Rates.StageAPI.{0}]
    [∀ p : Nat.Primes, Fr.API p] [∀ p : Nat.Primes, Cyc.PotentialLaw p] [Digit.ShellAPI]

lemma Plays.fire (h : v.Plays a r) (hv : a.Virtues) : v.Fire r := by
  intro s
  refine ⟨_,_,supply_fleet S.okLie v.l.kinematics v.l.familyLaw v.l.heights
    (W.rigorous _), ?_, h.warm hv⟩
  exact diary_admits (W.member _ _) (hv.playbill _) (hv.bravo _).refrain

end Visitor
end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
