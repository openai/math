module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.SunArc
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-!
# Scalar arc in paid deposits

A `LitSpoke` witnesses the packet scalar returning unit.
For the actual evaluated mark avatar see the Glint terminology.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory PIT Supply Emission Wall
open scoped NNRat

namespace PIT

structure Edict.LitSpoke {I D ι : Type} [AddCommGroup D] {M : Machine I}
    (c : Sun M) (e : Edict M D ι) (d : D) :
    Prop extends e.LitArc c d where
  units (a) : IsIso (e.program.test.gen.map (toLitArc.ray.app a))

class SpokeLaw : Prop where
  spoke {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {c : Sun M} {e : Edict M D ι} {d : D} :
    e.Basic → e.head.eff d → e.guard.OK e.st.U c.shot →
    c.Emits e.st.U e.toOrders d false →
    e.LitSpoke c d

end PIT

namespace Teller

variable [SpokeLaw] {I : Type} {R : Roster} {S : Wall.Shape R}

lemma Shell.Honest.lights
    {M : Machine I} {w : Wharf M} {P : Counter S w.st.F} {D : Shell w P}
    (h : D.Honest) {d : P.E} {c}
    (p : D.teller.emits (P.bill d) c false) :
    D.edict.LitSpoke c (P.bill d) := by
  refine SpokeLaw.spoke h.basic (P.accord.eff d) ?_ ⟨?_,by simp⟩
  · change w.guard.OK _ _
    rw [h.guard]
    exact Filter.Eventually.of_forall fun _ _ _ _ => trivial
  · intro q u
    exact (motion_iff ..).mpr (.inr (.inr (.ray c d.val q false p u)))

theorem Deposit.Fits.lights [Serre.Available.{0}] [Deposit.BillingLaw]
    {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P} {b : x.Buttons} {j : ℕ → ℕ}
    (h : D.Fits b j) (hne : P.costs.scalar.val ≠ 0) {r : ℚ≥0} (hr : 0 < r) :
    D.berth.B.edict.LitSpoke
      (D.sun ((r : ℝ) * D.price.depth)) (P.bill (r • P.costs.scalar)) :=
  h.window.honest.lights ⟨r,hr,(hne · |>.elim),rfl,rfl,by simp⟩

end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
