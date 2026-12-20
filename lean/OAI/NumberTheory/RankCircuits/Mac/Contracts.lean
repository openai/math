module
public import OAI.NumberTheory.RankCircuits.Mac.Ignition

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]

variable (D : Instrument E V)

/-- Fidelity deficit. -/
def debt (E : EC.Env) (f : Fuel) (X Y : V.Pt) :=
  Y.d X ^ 2 - topS.res (f.debit E)

/-- Masking lower bound, also for two states with an edge.
`w=0` is allowed if the second pose is colder or equal. -/
def Trade (S : V.Pt) : Prop :=
  ∀ {p X}, D.Trail p S X → ∀ {f g}, p.Fresh f → f.Swing g →
    ∀ {q Y c}, D.Fired q S (.burn f c) Y →
    ∀ {r Z b}, D.Fired r S (.burn g b) Z →
    ∀ w, (w = 1 ∨
      (w = 0 ∧ ∀ i t u, f.Has i t → g.Has i u → u ≤ t)) →
    (topS.res (f.sigma g))^2 ≤
      debt E f X Y + w * debt E g X Z + Y.d Z ^ 2
        + (topS.res (f.sigma g))^2 / topS.res (U^60) + 4

def CheapSpark (f : Fuel) (X Y : V.Pt) : Prop :=
  2 * D.fire f Y + debt E f X Y ≤ topS.res (U^1620)

/-- Trial pair upper bounds (d and tail). -/
def LiftOff (X : V.Pt) : Prop :=
  ∀ {f g : Fuel}, f.Swing g →
    ∀ {a}, |a| ≤ topS.res (U^930) →
      ∃ Y Z, D.CheapSpark f X Y ∧ D.CheapSpark g X Z ∧
        Y.d Z ≤ topS.res (f.sigma g)
          + topS.res (f.sigma g) / topS.res (U^55) + topS.res (U^820) ∧
        Y.tail Z a ≤ Normal.rtail (topS.res (f.sigma g)) a + topS.res (U^868)

/-- Dense-charge mutuality in relevant cases. -/
def Cooling : Prop :=
  ∀ d (f : Fuel) w u,
    D.fire f ((D.cost d).prox w u) ≤ w.E (fun i => D.fire f (u i))

end OAI.NumberTheory.RankCircuits.Harp.Instrument
