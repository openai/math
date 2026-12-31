module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Hear

/-! # Return flight interface -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Lab Wall PIT Emission Supply DG

/-- Return from a cofinal track change in fixed painting. -/
class RoundTrip : Prop where
  back [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
    {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
    {R : Roster} {S : Wall.Shape R}
    {F : Face} {m n : T.Records} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U F) (x.wide p n) P}
    {d d'} :
    D.Airport b j → E.Airport b j → D.LiftOff E (.id _) 1 →
    x.Age U b j d F m → x.Age U b j d' F n →
    d ⊆ d' → (∃ c ∈ d, ∀ c' ∈ d', c'.tempo ≤ c.tempo) →
    E.Hear D b j (.id _) 1

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
  {F G : Face} {m n : T.Records} {P : Counter S F} {Q : Counter S' G}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U G) (x.wide p n) Q}
  {f : Counter.Map P Q} {r : ℝ}
  {w : Plank P.ι} {z : Plank Q.ι}

lemma Hear.congr (h : D.Hear E b j f r)
    {g} (l : Counter.Map.Incl (P := P) (Q := Q) g)
    (e : l.good.deskHom h.target.fits.healthy = h.incl.good.deskHom h.target.fits.healthy) :
    D.Hear E b j g r where
  source := h.source
  target := h.target
  incl := l
  dim := h.dim
  signal u := by
    rw [e, show g.route = f.route from congrArg Desk.Hom.route e]
    exact h.signal u

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
