module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalAtSlotAPI
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.RenewalTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Price of a twist; transfer liftability to slots
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

private theorem rational_congr {R : Arith} {A B : R.Bundle} {x : A.Cut} {y : B.Cut}
    (e : A = B) (h : HEq x y) :
    A.Rational x → B.Rational y := by
  subst B
  cases h
  exact id

namespace WireSys.SubRightAct

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G]
variable (D : R.wires.SubRightAct (TimeGroup G))
variable (close : Bool) (v : Place R) (c : ℝ)

local notation "H" => D.sub.horiz close

theorem twist_rank (X) : R.rank ((D.twist close v c).g X) = (H).R.rank X :=
  (H).realize.rank_eq X

theorem twist_affine : (D.twist close v c).Affine 1 c := by
  intro X
  have hk : R.rk ((H).realize.c X) = (H).R.rk X :=
    (R.rank_iso ((H).realize.fiber.app X)).trans ((H).realize.rank_eq _)
  change R.deg (v.shift (c / v.weight) ((H).realize.c X)) = _
  rw [Place.deg_shift, ← (H).realize.deg_eq, hk, one_mul,
    mul_div_cancel₀ c v.weight_pos.ne', mul_comm _ c]
  rfl

theorem twist_reflectsRat (h : (H).realize.CutExact) :
    (D.twist close v c).ReflectsRat := by
  intro A x hx
  have hr : ((H).realize.bundle A).Rational ((H).realize.g.sub x) := by
    apply (Bundle.rational_shift_iff v (c / v.weight)).mp
    refine rational_congr (D.twist_bundle close v c A) ?_ hx
    show HEq (((H).realize.g.seq (AF.id _)).sub x) ((H).realize.g.sub x)
    rw [(H).realize.exactG.seq_sub, AF.id_sub]
  apply Bundle.d_ne_bot.mp
  rw [← h]
  exact Bundle.d_ne_bot.mpr hr

end WireSys.SubRightAct
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor] {l : t.Label G} {m : PrimeMotion P G}
variable {I : Type} {U : UFrame I} {close : Bool}

/-- Liftability through twists gives liftability through the slot jet, even
when the compensating shift `c` in slot width does not stay bounded. -/
theorem liftable_slot (facts : ∀ {w f}, l.SlotOK w f → SlotFacts m close l w f)
    (hcut : (m.horiz close).realize.CutExact)
    {A B : I → (m.horiz close).R.Bundle} {r : RelSeq A B} {v : Place R} {c : I → ℝ}
    (hr : Post.Liftable (fun i => m.twist close v (c i)) U r)
    (w : ℝ) {g : Profile G} (hg : l.SlotOK 0 g) :
    Post.Liftable (fun i => m.atSlot close l (w + c i) g) U r := by
  have st (i : I) : SlotFacts m close l (w + c i) g :=
    facts ⟨hg.toFirm,
      .inr (hg.fits.resolve_left (not_lt.mpr g.mass_nonneg))⟩
  refine Post.Liftable.transfer _ hr (fun i => m.D.twist_reflectsRat close v (c i) hcut)
    (fun i => m.D.twist_rank close v (c i)) tendsto_const_nhds
    (tendsto_const_nhds (x := g.moment))
    (tendsto_const_nhds (x := l.slotCost g + (w - g.mass) * g.moment))
    (fun i => (st i).rank) ?_
  intro i X
  have aff : (m.twist close v (c i)).Affine 1 (c i) := m.D.twist_affine close v (c i)
  rw [(st i).affine X, aff X]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve
