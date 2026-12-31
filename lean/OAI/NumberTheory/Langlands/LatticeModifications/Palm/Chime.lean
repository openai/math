module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pulses

/-!
# Pulse, flatness and darkness at a VP deposit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG PIT Supply Emission Wall Teller Lab

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {R : Roster} {S : Wall.Shape R} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {n : ℕ → ℕ}
structure Chimes (D : Deposit (m.station U F) (x.wide p m) Q)
    (a : D.berth.feasible) : Prop where
  pulse (d : Q.E) (z) {y w} (e : (PIT.relief D.berth.B.edict.head.eff).edge y w) :
    y - w = d.val →
    Pulses ((D.berth.till a).mark d) (D.berth.seed.map (.vertical z e))
  flat (r : ℚ≥0) (X) : Nonempty (X ≅ ((D.berth.till a).mark (r • Q.costs.scalar)).obj X)
  dark (r : ℚ≥0) : 0 < r → D.q.W ≤ (r : ℝ) * D.price.depth →
    ∀ X, ((D.berth.till a).mark (r • Q.costs.scalar)).arrow X = 0

class ChimeLaw : Prop where
  get [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {Q : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) Q}
    {b : x.Buttons} {n : ℕ → ℕ}
    (h : D.Fits b n) (a : D.berth.feasible) : Chimes D a

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
