module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Report
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Print
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Multiplex
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.CommonCouponProof
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Take
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.PressureClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SessionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.EchoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.IcingBandClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.TilingProof

/-!
# Local Rank for a headliner
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open ArithmeticIntersections Arith PressureRoots
open CloseBox

variable [DayKit]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {K : LabelKit} {R : RateAtlas K}
    {B : Base} [B.Valid] [SlopeTensor B.R]
    {P : PlaceTower} {f : Festival B P R}

attribute [local instance] pinSupply haveTrajectory Plaque.tiling

public theorem allCoupons {f : Fleet R p} (rig : f.Rigorous) (l : S.Scope p) :
    ∃ J, AllCoupons f l J := by
  have api : Seed.Season f l :=
    { rig := rig
      rank := fun h => h.rankLaw
      ok := S.okLie
      hh := l.heights
      axis := FieldSetup.Scope.Quake.axisAPI
      trade := Rates.Close.tradeLaw rig
      sh := shutters rig
      clarity := clarity rig l
      radial := radial rig S }
  have op := FieldSetup.ordered_open (S := S) p
  exact multiplex (commonCoupon api (Rates.Close.icingBand rig l))
    (commonWings rig S.okLie op (flaps rig l)) rig op
    (fun q => (FieldSetup.Scope.Quake.axisAPI q).toAhead)

public theorem local_rank (h : f.Headliner)
    (l : S.Scope p) :
    ∃ J, ∀ w : Word l, Report w (studio S f p) J := by
  let : Flume := concreteFlume
  obtain ⟨_,gazette⟩ := (pressure h).1
  obtain ⟨cen,⟨e⟩,sweep⟩ := sessions h S p
  let := cen
  have rig := (h.ready p).rigorous
  obtain ⟨J,coupon⟩ := allCoupons rig l
  refine ⟨J, fun w => ?_⟩
  have tr := take_transcript (fun hr => Duration.bridge h hr) e w
  exact report rig (rig.boxLaw sweep)
    (gazette F S p l w).bulletin tr (rig.radio sweep l)
    (fun q => (FieldSetup.Scope.Quake.axisAPI q).toAhead) coupon

public theorem forPalace (V : Palace S) [V.Excellent]
    (l : S.Scope p) :
    ∃ J, ∀ w : Word l, Report w (studio S V.f p) J := by
  exact local_rank V.headliner l

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
