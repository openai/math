module

public import OAI.NumberTheory.Langlands.LatticeModifications.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# Painting over years
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Supply Emission Wall

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {Q : Counter S F}
    (D : Deposit (m.station U F) (x.wide p m) Q)

/-- Wide tester with unary payment orders at a counter. -/
abbrev layer :=
  D.edict (x.wharf m U F)

variable [Serre.Available.{0}]

/-- Add the amber reader for the specific geometry. -/
@[instance_reducible] def paint : x.Painting U F m Q.Yaw Q.ι where
  head := Q.ledger.heading
  orders := D.layer.toOrders
  reader := D.office.reader U

lemma paint_edict : D.paint.edict = D.layer := rfl

def door := D.paint.door Q.costs.E.zero_mem

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

/-!
# Width-only axes at a paid tester
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Emission Wall

lemma rate_zero {I D : Type} [AddCommGroup D] [Module ℚ D] (w : Qty) :
    rate (I := I) w (0:D) = w.path :=
  AddMonoidHom.ext fun _ => Entry.ext rfl rfl (smul_zero _)

namespace Deposit.Fits

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {Q : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

variable (h : D.Fits b j)
include h

lemma window : D.Window (x.wharf m U F) where
  toPosted := h.toPosted
  wharf := h.age.choose_spec.basic.toBasic
  ci := h.ci
  guard := rfl
  aboard := h.aboard
  floor := h.floor

theorem bright {w} (s : F.Sunray w) :
    (x.axis b j m w).Bright w.path D.layer := by
  have l := h.healthy.live_hor s.supports s.nonneg s.ne
  have wh := (h.toPosted.ledger.heading.bright l).1
  rw [← rate_zero]
  exact h.toPosted.bright (w := x.wharf m U F) l (h.width w wh)
    (m := w.height j) (by rw [h.dim, Qty.height,Qty.lit_white wh,Face.light]; exact le_rfl)

end Deposit.Fits
end OAI.NumberTheory.Langlands.LatticeModifications.Teller
