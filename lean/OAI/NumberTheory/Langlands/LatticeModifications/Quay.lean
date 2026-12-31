module

public import OAI.NumberTheory.Langlands.LatticeModifications.AngleProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# Shell comparisons on the quay
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT _root_.Filter
open scoped Ac

namespace PIT

private lemma nil {B : Bench} (p : Lamp B) {X : p.C} (S : Sb X) :
    p.ν (S.defect S) = 0 := by
  have e : S.proj.push S = ⊥ := by
    rw [← le_bot_iff, Mor.push_le_iff,Mor.pull_bot,Sb.ker_proj]
  rw [Sb.defect,e]
  have z : IsZeroA (⊥ : Sb S.quot).obj :=
    IsZeroA.iff_elements.mpr fun x => (Sb.incl_monic _).eq_zero.mp ((⊥ : Sb S.quot).incl_mem x)
  exact (p.ν_iso z.isoZero).trans p.ν_zero

lemma Plate.alike_self {I : Type} {M : Machine I} {p : Lamps M}
    (P : Plate p) (s : Station I) (x) :
    P.Alike (R := M.R) P s x := by
  have e : Plate.retake (R := M.R) P = P := by
    funext i A
    exact dite_eq_left (show (M.revise M.R).V i A = M.V i A from rfl)
  rw [Plate.Alike,e, and_self]
  intro A m _
  unfold Ble Small
  simp only [nil, zero_div]
  exact tendsto_const_nhds

end PIT

namespace Teller
open Supply Wall Emission

variable [Serre.Available.{0}]
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R R' R'' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'} {S'' : Wall.Shape R''}
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records} {p : x.Wide}
    {C : Counter S'' F} {P : Counter S F} {Q : Counter S' G}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {E : Deposit (n.station U G) (x.wide p n) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

structure Shell.Opened (H : Shell (x.wharf m U F) C) (n : ℕ) : Prop where
  berth : H.berth.On n
  sent : H.paint.bill.Sent H.office
  exterior : H.paint.bill.Exterior
  regular : H.office.Regular (m.station U F) C.ledger.heading
  keystone : Keystone H.edict H.office

namespace Angle

variable {f : Counter.Map C P} {g : Counter.Map C Q} (a : Angle D E f g)
    {k r} (h : (D.corner f).Opened k)
    (s : D.Served r) (t : E.Served r)

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

include h s

lemma left_transit :
    Gantry.Transit (M := x.machine m) (R := (x.machine m).R)
      (m.station U F) C.ledger.heading (m.station U F) P.ledger.heading
      (D.corner f).office D.office.duo f.yaw.toAddMonoidHom where
  old := h.regular
  new := s.dawn.reg
  covers := Eventually.of_forall fun _ => .refl ..
  cut _ _ _ _ := Plate.alike_self _ _ _

omit s
include a t

lemma right_transit (i : (x.stage U).Includes F m G n) :
    Gantry.Transit (M := x.machine m) (R := (x.machine n).R)
      (m.station U F) C.ledger.heading (n.station U G) Q.ledger.heading
      (D.corner f).office E.office.duo g.yaw.toAddMonoidHom where
  old := h.regular
  new := t.dawn.reg
  covers := i.covers
  cut _ _ l b := a.similar l b


variable [LoginLaw] [SwitchgearAPI]

theorem right_welcome (i : (x.stage U).Includes F m G n) :
    Nonempty (Welcome (M := x.machine m) (R := (x.machine n).R)
      (D.corner f).paint.bill E.paint.bill g.yaw.toAddMonoidHom) := by
  obtain ⟨L,-⟩ := (LoginLaw.logins ..).transit (a.right_transit h t i)
  exact ⟨{
    src := ((D.corner f).office.lease (m.station U F)).pass false
    tgt := (E.office.lease (n.station U G)).pass false
    login := L
    old := le_rfl
    new := le_rfl
    live _ _ l := a.right.live t.on_.bond.healthy l
    awake := h.sent.awake h.exterior h.berth.polished.toProduction
  }⟩

omit t
include s

theorem left_welcome :
    Nonempty (Welcome (M := x.machine m) (R := (x.machine m).R)
      (D.corner f).paint.bill D.paint.bill f.yaw.toAddMonoidHom) := by
  obtain ⟨L,-⟩ := (LoginLaw.logins ..).transit (left_transit h s)
  exact ⟨{
    src := ((D.corner f).office.lease (m.station U F)).pass false
    tgt := (D.office.lease (m.station U F)).pass false
    login := L
    old := le_rfl
    new := le_rfl
    live _ _ l := a.left.live s.on_.bond.healthy l
    awake := h.sent.awake h.exterior h.berth.polished.toProduction
  }⟩

end Angle


namespace Deposit.Fits

variable (l : D.Fits b j)
include l

lemma dawn
    (c : ((x.stage U).bill F m).ClearView (x.viewer m))
    (reg : D.office.Regular (m.station U F) P.ledger.heading) :
    Gantry.Dawn (m.station U F) F.plainHead P.ledger.heading (x.viewer m) D.office where
  clear := ⟨c.dark,c.factor,fun w => c.capped _ w⟩
  reg := reg
  mask := rfl
  shades := l.shade
  high := l.high
  low := l.low

def welcome (l : D.Fits b j)
    (L : Login (R := (x.machine m).R)
      ((x.viewer m).gate (m.station U F) F.plainHead) (D.office.gate (m.station U F) P.ledger.heading) 0) :
    Welcome (R := (x.machine m).R) ((x.stage U).bill F m) D.paint.bill 0 where
  src := fun _ _ _ => True
  tgt := (D.office.lease (m.station U F)).pass false
  login := L
  old := le_rfl
  new := le_rfl
  awake := Playbill.awake _
  live _ _ h := by
    change F.White _ at h
    apply l.healthy.live_hor h.supports h.nonneg
    obtain ⟨r,e⟩ := l.one
    change F.slots = {r} at e
    obtain ⟨_,p⟩ := h.positive r (by simp [e])
    rintro rfl
    exact lt_irrefl _ p

end Deposit.Fits
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
