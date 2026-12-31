module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Escrow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Estimate
public import OAI.NumberTheory.Langlands.LatticeModifications.DrawShadowAPI.Canvas

/-!
# Escrow pays berth seeds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open PIT Wall Supply Lab Probe

variable {I D : Type} [AddCommGroup D] {M : Machine I}
    {R₀ : Roster} {S : Wall.Shape R₀} {F : Face} {Q : Counter S F}
    (P : Berth M D Q)

def span (x : P.B.seeds.Obj) := F.pack (P.B.grove.sheet x).tag.width

/-- Width and auxiliary bounds for a horizontal seed. -/
structure Window (x : P.B.seeds.Obj) (r : ℚ) (d : ℝ) : Prop where
  face : P.B.edict.st.F = F
  width (p : P.B.edict.Packet) :
    Q.width (P.B.test.label p) = F.pack p.val.tag.width
  label : P.B.label x = Q.hor (P.span x)
  span (j) : |P.span x j| ≤ r
  rank : PIT.rank M P.B.edict.st.U (P.B.grove.sheet x).box < d

variable {P} {n} (on_ : P.On n)
    {x : P.B.seeds.Obj} {r R : ℚ} {d : ℝ}
    (w : P.Window x r d)

include on_

private lemma cone_eq : P.B.test.cone = Q.cone :=
  on_.bond.accord.cone

include w in
lemma cell (p : P.B.edict.Packet) (rank : P.B.test.rank p = 1)
    (h : Q.cone.Pos (qr (Q.hor (P.span x)) + qr (P.B.test.label p)) ∧
         ∀ j, P.span x j + Q.width (P.B.test.label p) j < R) :
    P.B.Cell x p R d := by
  constructor
  · exact on_.polished.toSetup.live on_.polished.basic.heading _ _
      (by rw [cone_eq on_,w.label]; exact h.1)
  · rw [w.width] at h
    intro j hj
    rw [w.face] at hj
    rw [Playbill.plate_width]
    exact h.2 ⟨j,hj⟩
  · change _ * P.B.test.rank p < _
    simpa only [rank,mul_one] using w.rank

variable [CanvasLaw] [CastLaw] [DrawShadowAPI]
    [Test.TariffLaw] [FundingAPI] [GlimmerAPI] [Test.PushLaw] [Test.QuotedFundingAPI]

include w

/-- Uniform station estimate for a berth logbook. -/
theorem steady {z} (hz : z ∈ Q.cone.tube) {b K}
    (bank : P.B.Bank R b) (d0 : 0 ≤ d) (e : Q.Escrow z n r R (b*d) K)
    (a : P.feasible) :
    P.B.Steady ((P.till a).home.P.price z) (P.seed.obj x) K := by
  obtain ⟨σ,i,s,u,t,hu,f,l,rfl,budget,h⟩ := e
  rw [← cone_eq on_] at l hz
  have p := on_.polished.toStocked
  have g : P.mint.Good 1 := (Heart.master _).toGood
  refine P.B.steady p g ((DrawShadowAPI.draws p.correct g).seen x) f l hu
    ((p.rich.priced g.metal.complete).quoted hz) bank d0 budget ?_
  rintro p ⟨rank,q,hq,lab⟩
  exact cell on_ w p rank (by rw [lab]; exact h _ hq _ w.span)

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
