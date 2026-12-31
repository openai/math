module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageBooking
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.BookingProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.OfficeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageClosureAward
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageClosureBench
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DispProofClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Transverse
import OAI.NumberTheory.Langlands.FundamentalCurve.Game
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingClosureAria
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.ED.VH.ClosureVH
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CofferProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof

/-!
# Closing bookings on the ED spine
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections Arith

variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [SecondCountableTopology T.K]

attribute [local instance]
  TowerAPI.proved ResolutionAPI.proved_false
  BasedLifts.proved BasedUniqueAPI.proved BasedTestAPI.proved
  HaveBraidFee.proved HaveSpectrum.proved LevelSourceAPI.proved
  HaveMill.proved HaveAria.proved HaveWindowDepth.proved HaveSpot.proved HaveCompact.proved
  SetupPricesAPI.proof ParadeLiftAPI.proof PennantAPI.proof ParadeAPI.proof VH.proof

public theorem booking_spine (L : T.Level) : L.Booking := by
  have law (M : T.Level) := M.scales.translate (M.D.sub.horiz_valid false (by simp))
  let : T.Marshal := ⟨law⟩
  let := outlook_spine L
  let := benchKit_proved L
  let := T.feeLift_proved
  let := TotalOnKit.proved B.R
  let : L.Coffers := coffers_of
  let : L.BoxOffice := boxOffice (law L).lifts
  let := awards_spine T
  exact booking

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
