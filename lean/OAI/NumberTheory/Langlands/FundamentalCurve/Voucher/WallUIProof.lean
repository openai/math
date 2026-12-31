module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Completion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.WallUI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PassLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Voting
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Preview
import OAI.NumberTheory.Langlands.TapePrimes

/-! # Running the provisional preview -/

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

variable [PNT.PrimeTheorem] [HaveTapeTransfer] [ModesTheory.{0}]
variable [LimitsAPI] [DiagonalAPI] [LimitSpecAPI]
variable [GoodModelAPI] [HaveTapeDepth]

theorem WallUI.complete : WallUI where
  wall_ui {G} _ _ _ _ _ {L} {R} {P} {t} _ {l} {m} {I} {U} {k} {B} h A w := by
    obtain ⟨T,a,_,_,_⟩ := LimitsAPI.wide (auxFilter U) (fun _ => R)
    have : Ambient T := a.ambient
    obtain ⟨f, ⟨d⟩⟩ := DiagonalAPI.wide a
    obtain ⟨Q,vq,eq,_⟩ := Garden.vote_places d k.tape.places
    obtain ⟨s,hs⟩ := h.exists_preview (a := a.pass) (fun p => d.place (eq p)) vq
    have z := s.complete.1 A w
    rw [hs,sub_eq_self] at z
    exact (h.side A w).ui z.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
