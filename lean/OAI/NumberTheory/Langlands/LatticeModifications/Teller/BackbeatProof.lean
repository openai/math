module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SecondPulse
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin

/-!
# Matrix factorization pulse via yearly salary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Pillar Wall Supply

section

variable {I σ : Type} {M : Machine I}
    {s : Station I} {p : Lamps M} {O : Orchard σ}
    {q : Annual s p O Unit}

private lemma beats (pad : s.pad = 0)
    (e : q.Whole) (r : q.Ledger) {x a}
    (l : O.Live (q.ink x) a) :
    Repeats s x (q.plate 0 a) (q.lo 0 a) (q.rate * (q.W * O.gross (q.ink x))) := by
  have z {A m} (h : OrdMark s x A m) : q.z 0 A = q.ink x := by
    rw [Annual.z,Station.variety_eq (Station.variety_near h.width) pad]
    rfl
  have post {A m} (h : OrdMark s x A m) : q.Post 0 A m :=
    ⟨⟨e.awake, (z h).symm ▸ l.wide⟩,_,h⟩
  have v := l.valid
  constructor
  · exact fun _ _ h => (r.report (post h)).kill _ v
  · exact fun _ _ h => r.ble (e.low (post h) _ v)
  · intro A m h
    have t := (r.report (post h)).quote _ ((z h).symm ▸ l)
    rw [Annual.income,z h] at t
    exact t

end

lemma Deposit.Fits.lively [Serre.Available.{0}] [WageKit] [DepositLaw]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Emission.Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F} {D : Deposit (m.station U F) (y.wide W m) Q}
    {b : y.Buttons} {j : ℕ → ℕ}
    (h : D.Fits b j) : D.Lively := by
  intro p v g
  have l : D.orchard.Live (D.q.ink p.tag.width) (D.fee p.tag.yaw) :=
    h.toPosted.toValid.live v.live le_rfl
  have r := WageKit.ledger h.ready
  exact g.pulse v.swarm h.served.dawn.reg.reckons
    (h.ready.good.mono fun _ hi => hi.wr)
    (beats rfl h.whole r l)
    (beats rfl h.whole r (l.shift h.ready.sound h.ready.window.le))

theorem backbeatLaw [WageKit] [DepositLaw] [CastLaw] [LoginLaw] [DayLaw] :
    BackbeatLaw where
  test h := h.lively_backbeat h.lively

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
