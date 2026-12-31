module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Licenses
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press.Clarify
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight

/-! # Lantern clearing from royalties -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

namespace Press
variable {d : D.Die t} {q : Duo D.left D.right v} {R : ℚ}
variable (k : d.Press q R)
include k

theorem lit
    (z : Fissure.Licenses) {w : D.Gears b n}
    (x : w.px.deck.Good) (y : w.py.deck.Good) :
    d.Lit w where
  x a := by
    have op := k.covered y a
    have m := k.unaryX _ op ((wy_yaw _ _).trans (y.yaw _))
    refine ⟨k.shines _ op, fun l => ?_⟩
    have uf : v.wharf.st.U = U := k.ready.fits.left.uf
    have f := l.swarm.forms k.wealth
    have o := tap a k.stockX (crossing k.ready a op.swarm)
      (fun i => (z.pay k.stockX (m i)).mercy) (by rw [uf]; exact f) k.wealth
    rw [uf] at o
    exact o
  y a := by
    have op := k.covered x a
    have m := k.unaryY _ op ((wx_yaw _ _).trans (x.yaw _))
    refine ⟨k.shines _ op, fun l => ?_⟩
    have uf : v.wharf.st.U = U := k.ready.fits.left.uf
    have f := l.swarm.forms k.wealth
    have o := tap a k.stockY (crossing k.ready a op.swarm)
      (fun i => (z.pay k.stockY (m i)).mercy) (by rw [uf]; exact f) k.wealth
    rw [uf] at o
    exact o

end Press
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
