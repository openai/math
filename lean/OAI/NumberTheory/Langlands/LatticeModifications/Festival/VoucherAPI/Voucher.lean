module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Motions
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint

/-!
# Interface: joint AJ stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open CategoryTheory.Langlands

open ArithmeticShtukas ArithmeticIntersections EN Arith Meters Reel Jensen

class VoucherAPI : Prop where
  issue {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [HaveSys] [Full B.R] (f : Festival B T R) {p : Nat.Primes}
    [GenericKit.{0}] [SlopeTensor B.R] [(B.prime p).Central]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (s : SkySample (B.prime p) C)
    [f.lift.Sound]
    (h : ∀ i, f.sky.reg (f.screen.sample (p := p) i))
    {a : Archive B} {m : Marking B}
    (ar : a.Valid) (hm : f.mark ≤ m) (sound : m.Sound) (joint : m.Joint)
    (hj : Marking.Joint (a.marking ⊔ m)) :
    (s.tour m).Valid ∧
    (∀ ⦃S U⦄, Guitar S U →
      (f.soloist s).vocal.Motions (f.choir s.e) S U ((s.tour m).raw S U)) ∧
    (f.soloist s).vocal.Runs (f.choir s.e) ∧
    (f.soloist s).vocal.Playbill (f.choir s.e) (s.tour m).mixer

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
