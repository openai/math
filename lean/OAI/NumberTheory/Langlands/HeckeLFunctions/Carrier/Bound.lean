module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail.Actor
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Rail.Station
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool

/-! Transfer detector estimates to tensor height. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open Analysis.Langlands

open FundamentalCurve Forms _root_.CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

section

open Shadow Pairing Axes

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  {X : Axes K n} {C : X.Colors} {m : Metering K}

variable (X m)

def Estimate (t : K.T n) (c : ℝ) : Prop :=
  ∀ b : X.Actor, ∃ a : X.Anchor m b.act, ∀ {x d}, Phi.SquareLift x d →
    c ≤ b.price |d| + ‖PSquare.map a.j.toContinuousLinearMap t -
      intoSquare b.price.q x‖

variable {X m}

namespace Rail

variable [Points.HeightAPI k]
  (r : Rail C m) (im : m.Imprints)
  {t : K.T n} {c : ℝ} (h : Estimate X m t c)

include h im

theorem actor_le (b : X.Actor) : c ≤ (r.disk b.act).cost t := by
  obtain ⟨a, e⟩ := h b
  let z := PSquare.map a.j.toContinuousLinearMap t
  have wc (w) : c - ‖z - w‖ ≤ gamma b.price w := by
    refine (intoSquare_dense b.price.q).induction_on w
      (isClosed_le (by fun_prop) (continuous_gamma b.price b.good)) ?_
    intro x
    apply ((gamma_spec b.price b.good).ordinary x).2
    rintro _ ⟨d, hd, rfl⟩
    exact sub_le_iff_le_add.mpr (e hd)
  rw [Disk.cost_eq, r.is_anchor im b a]
  simpa only [sub_self, norm_zero, sub_zero] using wc z

theorem le {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R}
    (many : Trop.ManyUnits k R) (hr : X.meter.Rational ρ) (a : (r.disk ρ).Anchored) :
    c ≤ (r.disk ρ).cost t := by
  obtain ⟨b, f, e⟩ := r.actor many hr
  exact (r.actor_le im h b).trans (e.cost (r.good many hr) (r.good b.good b.rat) a _)

end Rail
end

namespace Rail

open Scope Shadow
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : Scope C} {n : ℕ}
  {k : Type} [Field k] [Points k]
open Pairing
variable {T : Scope C} {U : Studio T k} {V : U.Venue S n} {v : V.Valid}
  {a : v.hall.Action} {m : Metering U.K} (r : Rail (v.colors a) m)

theorem estimate [Points.HeightAPI k] (p : r.plane.Valid) (im : m.Imprints)
    (s : System r.plane.disks)
    {t c} (h : Estimate a.axes m t c) :
    c ≤ r.plane.height t := by
  apply (s.glb t).2
  rintro _ ⟨⟨X, b⟩, ab, rfl⟩
  change (r.plane.disk b).Anchored at ab
  change _ ≤ (r.plane.disk b).cost t
  obtain ⟨i, hi⟩ := r.plane.D.pool.wire_onto ⟨X, b.pos⟩
  obtain ⟨hs, e⟩ := r.here p (r.plane.D.pool.single _ _ hi) b
  rw [e] at ab ⊢
  exact r.le im h (b.many p.priced) hs ab

end Rail
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
