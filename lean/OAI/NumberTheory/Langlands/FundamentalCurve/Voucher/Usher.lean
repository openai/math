module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Tender
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelNear

/-! # Seats and carriage -/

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
variable {d : Depot a k} {r : Ballot a F l m l' m'}
variable {A B : I → m.H.Bundle} {C D : T.Bundle}
variable {b : Bridge a (Post.bundles d.ground A) C}
variable {c : Bridge a (Post.bundles d.ground B) D}
variable (x : d.Ticket r b) (y : d.Ticket r c)
variable {u w : ℝ} {f g : Profile G} {p : Nat.Primes}
variable [SetupPricesAPI] [RatesAPI]

namespace Ticket

variable [EvalMPAPI]

def seat : RenewSeat a m false l l' d.c A x.flag where
  slot w _ hf := x.pay w (r.fair_rates.slotOK.symm ▸ hf)

variable [RelAPI]

variable (h : Lift x.coach y.coach)

def route : x.flag.Map y.flag where
  tape w := (h.exists_plays (x.onTape w) _ (y.lit w)).choose
  slot := h.slot

omit [RatesAPI] [EvalMPAPI] in
lemma plays (w) : h.Plays (x.onTape w) (y.onTape w) ((x.route y h).tape w) :=
  (h.exists_plays (x.onTape w) _ (y.lit w)).choose_spec

lemma lifts : x.seat.Lifts y.seat h.rel (x.route y h) :=
  fun w _ hf => h.slot_lifts w (r.fair_rates.slotOK.symm ▸ hf)

lemma route_valid : (x.route y h).Valid l' where
  eval {w f} _ _ hf := by
    rw [← r.fair_rates.slotOK] at hf
    rw [← x.eval w hf, ← y.eval w hf]
    exact Lift.Plays.eq (x.plays y h w) hf
  rad hp le hf := by
    rw [← r.fair_rates.slotOK] at hf
    rw [← r.uses] at hp
    rw [← x.rad_eq hp le hf, ← y.rad_eq hp le hf]
    exact h.rad hp le hf
  res w _ _ hf hg le := by
    rw [← r.fair_rates.slotOK] at hf hg
    rw [← x.res_eq w hf hg le, ← y.res_eq w hf hg le]
    exact h.res w hf hg le

lemma carries [DeviationAPI] : x.seat.Carries y.seat d.v where
  simple t ht := by
    obtain ⟨g,rfl⟩ := can_lift (X := x.coach) (Y := y.coach) ht
    exact ⟨_,x.route_valid y g,x.lifts y g⟩
  port _ _ _ _ e e' t ht := by
    rw [Post.rotateLiftable_iff (fun _ => (m.coh_twistMover ..).toValid)] at ht
    obtain ⟨g,rfl⟩ := can_lift (X := x.coach.withWire e) (Y := y.coach.withWire e') ht
    choose β hβ using fun w => g.exists_plays ((x.onTape w).withWire e) _ ((y.lit w).withWire e')
    refine ⟨⟨β,g.slot⟩,⟨?_,?_⟩,fun w _ hf =>
      g.withWire_slot e e' w (r.fair_rates.slotOK.symm ▸ hf)⟩
    · intro w f _ _ hf
      rw [← r.fair_rates.slotOK] at hf
      have hh := Lift.Plays.eq (hβ w) hf
      rw [On.withWire_ev, On.withWire_ev, x.eval, y.eval] at hh
      exact hh
    · intro p u w f hp le hf
      rw [← r.fair_rates.slotOK] at hf
      rw [← r.uses] at hp
      have hh := g.rad hp le hf
      rw [Coach.withWire_rad e _ hp le, Coach.withWire_rad e' _ hp le,
        x.rad_eq hp le, y.rad_eq hp le] at hh
      exact hh

end Ticket
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
