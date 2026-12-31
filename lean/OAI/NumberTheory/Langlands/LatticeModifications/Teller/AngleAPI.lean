module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerBerth

/-!
# Issuing charges on bare scenes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Emission Wall

variable [Serre.Available.{0}]

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

namespace Deposit

variable (D)

@[instance_reducible] def berth : Berth (x.machine m) P.Yaw P :=
  ⟨D.paint.bill, P.bill⟩

def passbook : (x.scene U F m).Passbook P.dir :=
  D.berth.passbook _ D.door

/-- Dispatch at dimension t. -/
structure Sends (t : ℕ) : Prop where
  feasible : D.berth.feasible
  valid (c) : D.passbook.Valid c t
  sold (c) : (x.scene U F m).SoldAt c D.passbook.till.home P.dir.old D.passbook.seed 1

lemma Sends.passbook {t : ℕ} {D : Deposit (m.station U F) (x.wide p m) P}
    (s : D.Sends t) :
    D.passbook = D.berth.logbook (x.scene U F m) D.door s.feasible :=
  D.berth.passbook_eq _ _ _

end Deposit

def Compares (D : Deposit (m.station U F) (x.wide p m) P)
    (E : Deposit (n.station U G) (x.wide p n) Q)
    (f : C.dir.desk.Hom P.dir.desk)
    (g : C.dir.desk.Hom Q.dir.desk) : Prop :=
  ∀ c d s, C.dir.Eligible s →
    (x.scene U F m).Tender c (x.venue U d G n)
      (F.route G) ((x.stage U).cast d F m G n)
      (E.passbook.issue d (g.script s))
      (D.passbook.issue c (f.script s))


/-- Unary deposit payment theorem interface. -/
class AngleLaw : Prop where
  single [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
      {b : x.Buttons} {j : ℕ → ℕ} :
    D.Fits b j → D.Sends (F.light j)
  compares [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
      {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
      {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
      {D : Deposit (m.station U F) (x.wide p m) P}
      {E : Deposit (n.station U G) (x.wide p n) Q}
      {b : x.Buttons} {j : ℕ → ℕ}
      (l : D.Fits b j) (r : E.Fits b j)
      {f : Counter.Map C P} {g : Counter.Map C Q}
      (a : Angle D E f g) :
    Compares D E (a.left.good.deskHom l.healthy) (a.right.good.deskHom r.healthy)

variable [AngleLaw]

theorem Deposit.Fits.sends (h : D.Fits b j) : D.Sends (F.light j) :=
  AngleLaw.single h

theorem Deposit.Fits.valid (h : D.Fits b j) (c) :
    D.passbook.Valid c (F.light j) :=
  h.sends.valid c

theorem Angle.compares {f : Counter.Map C P} {g : Counter.Map C Q}
    (l : D.Fits b j) (r : E.Fits b j) (a : Angle D E f g) :
    Compares D E (a.left.good.deskHom l.healthy) (a.right.good.deskHom r.healthy) :=
  AngleLaw.compares l r a

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
