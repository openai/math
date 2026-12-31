module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-! # Funds from a source quote -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

variable {b : A.ChartBook σ} {V : Venue (orthant σ)}
  {p : b.Bounty V} {T : Tariff}

variable {R' : Roster} {S' : Shape R'}
  {B : Ordnance S'} {τ : Type} [Finite τ]
  {d : B.Quote τ}
  {r : B.Call → A.Call → Prop}
  {f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)}

theorem Stable.funds_quote (h : p.Stable T)
    {x} {u : b.shelf.Active x} (i : d.Leg (b.quote x u) r f)
    {y} (hy : (orthant τ).NN y) {s t z}
    (c : d.q.dir.Cheap s t z (d.q.dir.old.vec y)) :
    V.Funds (Route.ofRat f (ic y)) (T.bill t z) (p.wage x (i.hom.script s)) := by
  rw [Route.ic_of_zero i.pass.zero]
  exact h.funds u (i.pass.safe.nn hy) (c.pass_old i.pass)

theorem Stable.through_quote (h : p.Stable T)
    {x} {u : b.shelf.Active x} (i : d.Leg (b.quote x u) r f)
    {s} (c : d.q.dir.Eligible s) :
    V.Through (Route.ofRat f (orthant τ).base) (p.wage x (i.hom.script s)) :=
  let ⟨_, _, q⟩ := c.reach d.healthy.valid (orthant τ).unit_pos
  ⟨h.isCharge u (i.eligible c), _,h.funds_quote i (orthant τ).unit_pos.nn q⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
