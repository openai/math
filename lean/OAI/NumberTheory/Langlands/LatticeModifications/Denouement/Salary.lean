module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Ignite
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.CartShow
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# Salary day

Pulling paid wages to bare actors at any seal section.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
open Supply Emission

variable [Serre.Available.{0}]
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

abbrev house (D : Deposit (m.station U F) (x.wide p m) P) : Folio (x.machine m) P.Yaw P.ι :=
  ⟨D.paint.bill.edict,D.paint.bill.reader,(x.stage U).hedge m F,D.paint.bill.stamp⟩

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [SealLaw] [Price.InitialAPI] [CurtainLaw N] [BookLaw]
    [DepositLaw] [AngleLaw] [LetterLaw] [Ignition N]

theorem salary {k : Bench.Cart (x.machine m).bench N} {c e} (f : (x.stage U).Fair k c F m e)
    (h : D.Fits b j) {t} (g : (house D).Patron k P.footing.cone .full t)
    {s} (u : P.dir.Eligible s) (v : Split P.dir.desk s) :
    D.passbook.issue c s ∈ (x.venue U c F m).curtain e := by
  have l : Letter D.berth (F.light j) h.sends.feasible .full :=
    LetterLaw.write h.served.on_ h.served.paid
  have i := l.tender (A := x.scene U F m) (i := D.door)
    f.carnival.acoustic.ready (h.valid c) u
  have w := Ignition.fuse (P := P) (q := P.bill) g l u v
  refine CurtainLaw.ticket (A := x.scene U F m) (t := t)
    (W := D.berth.scene.sec .full) f.carnival l.license g.carnival.toFestive ?_ i (l.through u) w
  exact Hedge.yaw f.curtain k (relief.reindex 0 (fun _ _ => P.costs.E.zero_mem)) g.carnival.rides

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
