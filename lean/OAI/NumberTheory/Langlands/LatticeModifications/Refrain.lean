module

public import OAI.NumberTheory.Langlands.LatticeModifications.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneRetake
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

/-!
# Repeating a paid booth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Supply PIT Emission Wall Filter

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable {I J : Type}

namespace PIT

def Plate.reprise {M : Machine I} {p : Lamps M} (u : Plate p) (r : J → I) :
    Plate (M := M.retake r) (fun j => p (r j)) :=
  fun j => u (r j)

end PIT

namespace Teller

def Reel.reprise {M : Machine I} {D : Type}
    (q : Reel M D) (r : J → I) : Reel (M.retake r) D where
  pass w a j := q.pass w a (r j)

abbrev copybook {T : Theme I} (m : T.Records) (r : J → I) : (T.pull r).Records :=
  fun j => m (r j)

variable {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {g : (x.pull r).Buttons} {n : ℕ → ℕ}

namespace Deposit

structure Refrain (r : V.Reindex U)
    (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P) : Prop where
  plate {w a} : P.ledger.live w a → ∀ k,
    let l := (D.office.duo.cut a k).reprise r
    let p := E.office.duo.cut a k
    OrdLE ((copybook m r).station V F) w l p ∧
      OrdLE ((copybook m r).station V F) w p l
  reel {w a} : P.ledger.live w a →
    ∃ q : Reel (x.machine m) P.Yaw,
      q.Reliable D.award (m.station U F) w a ∧
      (q.reprise r).Reliable E.award ((copybook m r).station V F) w a ∧
      q.Knits (m.station U F) w a

end Deposit
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
