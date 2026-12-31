module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Tickets
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Rain
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.RAM
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Wind
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Spotlight
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Refresh
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Revenue
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House.HouseLift
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House.HouseGate
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Retune.Dials
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Glow

/-!
# Honoring the warranties
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Mandate Worth Ministry Supply Custodian

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {Ω : Mask S} {e : Eagle P.s Ω}

variable {I : Type} {M : Machine I} {r : Cab M P}
  {H J : Qty} {u : S.clock.Pigment → ℝ}
  {d : Dealer S} {b : Bid}

variable {allows : Province l → Prop}
  [Serre.Available.{0}]

structure Showtime (r : Cab M P) (d : Dealer S) (e : Eagle P.s Ω)
    (allows : Province l → Prop) : Prop where
  site : P.Good
  rent : e.rent = P.rent
  wind : Wind e.toAirspace e.P d
  current : Current (r.floor e) allows
  rain : Rain (r.floor e)
  bank : Clerk.Bank (r.floor e) P.feather.paint
  aura : Clerk.Aura (r.floor e) P.feather.paint
  tickets : Tickets (r.floor e) allows

namespace Showtime

variable (k : Showtime r d e allows)
  [PrintingKit] [PeriodKit]

include k

private lemma wins (t : CallSign P d b H J u) :
    ∃ v : Vista e, v.u = u ∧ v.b.Good ∧ v.b.Weakens b ∧
      (stage (r.floor e) allows).Awards v H J :=
  k.current.awards k.rain (k.wind _ (t.bold k.site) _ t.wins)
    (t.west k.site ..) (t.east k.site ..)

variable [RecoveryKit] [Visibility]
  [LengthComplete (Clerk.dial (r.floor e)).D]

private lemma honors :
    Honors (P := P) d r.wheel e r.Z r.year r.W where
  gate t := by
    obtain ⟨v,rfl,_,we,aw⟩ := k.wins t
    exact k.current.standing.marquee aw t.good we
  lift {b H J u} t {g} clear {C} bound hi hj T a ha := by
    obtain ⟨v,rfl,_,we,aw⟩ := k.wins t
    let w := stage (r.floor e) allows
    have s := k.current.standing
    have cross : w.Crossings v H J :=
      ⟨k.current.trades (t.west k.site ..),
       fun _ _ => k.tickets.switch _ _ _⟩
    have p : (0 : ℝ) < a := Rat.cast_pos.mpr ha
    have pc := Rat.cast_pos.mp (t.good.k_pos.trans_le bound)
    have δ := mul_pos pc ha
    have margin : w.Clearance v H J a (C*a) := by
      refine ⟨ha,?_,?_⟩
      · rw [Rat.cast_mul]
        exact mul_le_mul_of_nonneg_right (we.k.trans bound) p.le
      · intro x F G m hx duet xw yw
        refine k.current.drains k.bank k.aura duet v ?_
        rw [xw,yw]
        exact t.fund k.site r s.eagle k.rent clear hi hj ha δ rfl hx
    obtain ⟨B,hB,prot⟩ := k.tickets.joint
    refine Guard.flammable (B := B) ?_ k.tickets.theatre
      (s.kindled aw cross margin T)
    refine ⟨?_,s.split.bisects,fun _ => white_smul_pos (t.westWhite k.site r),
      k.tickets.source,hB,?_⟩
    · exact mul_pos (mul_pos (v.factor ▸ aw.sunny.factor_pos) T.pos) (pow_pos p _)
    · intro b p
      apply prot a ha T
      rw [← add_smul]
      exact white_add_union (white_smul_pos t.left (add_pos p δ))
        (white_smul_pos t.right δ)

theorem warranty : Warranty d r e := by
  have p : Retune r.wheel (r.station P.F) := ⟨rfl,rfl,rfl,rfl,le_rfl⟩
  exact ⟨fun t => p.marquee (k.honors.gate t),
    fun t _ c _ b x y T => p.luminous (k.honors.lift t c b x y T)⟩

end Showtime
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
