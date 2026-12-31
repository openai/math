module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Hom

/-!
# Reprise via a paid link
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Supply PIT Emission Wall _root_.Filter

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
open Lab

namespace PIT.TillLink

variable {I D J ι : Type} [AddCommGroup D]
    {M : Machine I} {M' : Machine J}
    {B : Playbill M D ι} {C : Playbill M' D ι}
    {f : B.seeds.Map C.seeds} {L : Lab ι} {w : ℝ}

def fromSource (h : TillLink B C f L (.id _) w) :
    TillLink B B (.id _) L (.id _) (h.x/h.x) where
  σ := h.σ
  d := h.d
  s := h.s
  t := h.s
  route _ := rfl
  covers := h.covers
  a := h.a
  b := h.a
  x := h.x
  y := h.x
  src := h.src
  tgt := h.src
  high := h.high
  faired := Roll.Faired.identical ((h.a.roll B).matchPost (Iso.refl (𝟭 _)))

end PIT.TillLink

namespace Teller

variable [Serre.Available.{0}] [Price.InitialAPI] [BookLaw] [SealLaw]
    [DayLaw] [DepositLaw] [AngleLaw] [BerthLaw]

variable {I J : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {V : UFrame J} {F : Face}
    {r : V.Reindex U} {m : T.Records} {p : x.Wide}
    {R : Roster} {S : Wall.Shape R} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit ((copybook m r).station V F)
      ((x.pull r).wide (fun i => p (r i)) (copybook m r)) P}
    {b : x.Buttons} {g : (x.pull r).Buttons} {n : ℕ → ℕ}

theorem reissued_of_link (l : D.Fits b n) (k : E.Fits g n) {w}
    (h : TillLink D.paint.bill E.paint.bill ((reprise x m r F).seeds P.ledger.heading.eff)
      P.footing.cone (.id _) w) :
    Reissued r D E := by
  have u := l.served.on_
  have v := k.served.on_
  have pass := Direction.Pass.refl P.dir
  have right : D.berth.Voyage E.berth (A := x.scene U F m) (B := (x.pull r).scene V F (copybook m r)) D.door E.door
      ((reprise x m r F).seeds F.plainHead.eff) (.id _) :=
    ⟨_, ⟨_,_,rfl,fun _ _ => rfl⟩, .of_link u v pass.finance h,by
      unfold Hedge.Reprise.seeds Deposit.door Years.Painting.door; erw [Graph.Map.box_comp, Graph.Map.box_comp]; rfl⟩
  have left : D.berth.Voyage D.berth (A := x.scene U F m) D.door D.door (.id _) (.id _) :=
    ⟨_, ⟨.id _,.id _,Graph.Map.box_id.symm,fun _ _ => rfl⟩, .of_link u u pass.finance h.fromSource,rfl⟩
  intro c d s g
  obtain ⟨_,o⟩ := u.serving.opens (A := x.scene U F m) D.door
  have ready := (l.age.choose_spec.lights c).ready
  have j := (right.iff_pays o v pass ready (k.age.choose_spec.lights d).staffed (k.valid d) g).mpr
    (left.pays o u pass ready (l.valid c) g)
  rw [Desk.Hom.script_id] at j
  exact j

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
