module

public import OAI.NumberTheory.Transcendence.MixedTate.Period
public import OAI.NumberTheory.Transcendence.Groups.RSys.GoursatDefs

/-!
# Intersection supplement to the joint comparison theorem
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

/-- Intersection of the finite systems exactly the common Kummer part. -/
def IntersectionTheorem : Prop :=
  ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {A : HSys n} {T : HSys m}, IsOneMotivic A → IsMixedTate T →
    hTate.GeneratedBy A → hTate.GeneratedBy T →
    ∀ {b : Type} [DecidableEq b] [Fintype b] {J : HSys b},
      KummerPart (commonLogs A T) J →
      A.Principal ⊓ T.Principal = J.Principal

end OAI.NumberTheory.Transcendence.MixedTate
