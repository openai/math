module

public import OAI.NumberTheory.Langlands.LatticeModifications.Refrain
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-!
# Paying in reprise
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open _root_.CategoryTheory DG Supply PIT Emission Wall _root_.Filter

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}]
variable {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {g : (x.pull r).Buttons} {n : ℕ → ℕ}

theorem reprise (x : Years K T) (m : T.Records) (r : V.Reindex U) (F : Face) :
    ((x.stage U).hedge m F).Reprise r
      (((x.pull r).stage V).hedge (copybook m r) F) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,r.tendsto⟩

def Reissued (r : V.Reindex U)
    (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P) : Prop :=
  ∀ c d s, P.dir.Eligible s →
    (x.scene U F m).Tender c ((x.pull r).venue V d F (copybook m r))
      (.id _) ((((x.pull r).scene V F (copybook m r)).gen d).pre
        ((reprise x m r F).seeds F.plainHead.eff))
      (E.passbook.issue d s)
      (D.passbook.issue c s)

class RefrainLaw : Prop where
  reissued [Serre.Available.{0}]
    {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {g : (x.pull r).Buttons} {n : ℕ → ℕ} :
    D.Fits b n → E.Fits g n → D.Refrain r E → Reissued r D E

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
