module

public import OAI.NumberTheory.Langlands.LatticeModifications.Register.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Direction.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Budgets as credit lines
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab

theorem Lab.Route.ic_of_zero {σ τ : Type} {p : Route σ τ}
    (h : p 0 = 0) (y) : p (ic y) = ic (p.vec y) := by
  rw [p.formula,h,zero_add,p.lin_ic]

variable {σ τ : Type} {L : Lab σ} {M : Lab τ} {d : Direction L} {e : Direction M}
    {R : Register d} {T : Register e}
    {dim : ℕ} {K : Tariff}
    {s : d.desk.Script} {t : RateTag} {r : ℝ}

namespace Register.Valid

theorem funds (v : R.Valid dim K) {y} (b : d.Cheap s t r y) :
    R.home.Funds (ic y) (K.bill t r) (R.pay s) := v.bound b

theorem through (v : R.Valid dim K) {y} (b : d.Cheap s t r y) :
    R.home.Through (ic y) (R.pay s) :=
  (v.funds b).through (v.charge_pay b.sound)

theorem through_old (v : R.Valid dim K) (b : d.Eligible s) :
    R.home.Through (d.old L.base) (R.pay s) := by
  obtain ⟨_,_,h⟩ := b.reach v.direction L.unit_pos
  rw [Lab.base,Route.ic_of_zero v.direction.zero]
  exact v.through h

theorem through_pass (v : T.Valid dim K)
    {p : Route σ τ} {f} (g : d.Pass e p f)
    (a : d.Valid) (b : d.Eligible s) :
    T.home.Through (e.old (p L.base)) (T.pay (f.script s)) := by
  obtain ⟨_,_,h⟩ := b.reach a L.unit_pos
  rw [Lab.base,Route.ic_of_zero g.zero,Route.ic_of_zero v.direction.zero]
  exact v.through (h.pass_old g)

theorem through_finance (v : T.Valid dim K)
    {p : Route σ τ} {f} (g : d.Pass e p f)
    (b : d.Eligible s) {y} (hy : d.cone.Pos y) :
    T.home.Through (f.route (ic y)) (T.pay (f.script s)) := by
  obtain ⟨_,_,_,_,h⟩ := b
  obtain ⟨_,k⟩ := h.reach hy
  rw [Route.ic_of_zero g.at_zero]
  exact v.through (k.pass g)

end Register.Valid

end OAI.NumberTheory.Langlands.LatticeModifications
