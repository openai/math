module

public import OAI.NumberTheory.Langlands.LatticeModifications.Direction.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map

/-! Fare comparison supplied by a counter map. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open Lab

variable {R R' : Roster} {S : Shape R} {T : Shape R'}
    {σ τ : Type} [Finite σ] [Finite τ] {P : Counter S σ} {Q : Counter T τ}

theorem Map.Good.pass {f : Map P Q} (h : f.Good)
    (p : P.Healthy) (q : Q.Healthy) :
    P.dir.Pass Q.dir (Route.ofRat f.base) (h.deskHom q) := by
  refine ⟨by simp, ?_, h.safe_base, h.safe q p, f.square⟩
  change f.route 0 = _
  simp [route]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
