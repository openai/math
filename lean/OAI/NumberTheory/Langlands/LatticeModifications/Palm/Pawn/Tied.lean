module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind

/-!
# Simultaneous calibration across a pawn
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

abbrev torch := P.w.pull P.pull
abbrev recs := m.pull P.pull

abbrev Ray := (wedge F P.a).Ray
abbrev fee := XP.fan F P.a
abbrev sweep := Fee.stencil F P.fee

def stencil (j) : Stencil P.Ray (P.Q j).ι where
  origin := 0
  dir i := P.ration j (P.sweep.dir i)

structure Spine where
  d : P.Ray → ℕ
  ruler : Ruler (Course.machine (x.machine m)) ℚ (Line ℚ d)

variable {P} (t : Spine P)

@[instance_reducible]
def Spine.wing (j) : Ruler (x.machine m) (P.Q j).Yaw (Line ℚ t.d) where
  reel := (t.ruler.retake (Sigma.mk j)).reel
  tag i :=
    ⟨(t.ruler.tag i).width, fun v => (t.ruler.tag i).year ⟨j,v⟩, P.ρ j (t.ruler.tag i).yaw⟩

/-- Simultaneous calibration in edicts. -/
structure Spine.Tied : Prop where
  flat : t.ruler.Calibrated (P.torch.decree P.V F P.a P.recs) P.sweep
  row : ∀ᶠ j in P.J.f, (t.wing j).Calibrated (P.D j).layer (P.stencil j)

class TieLaw : Prop where
  tie {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Pawn x U F m p} {b n} : P.Fits b n → ∃ t : P.Spine, t.Tied

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
