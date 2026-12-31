module

public import OAI.NumberTheory.Langlands.Colors
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Computing color prices of included actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing
open scoped RealInnerProductSpace

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} {X : Axes K n} {C : X.Colors}

section

variable {R L : Type} [CommRing R] [Algebra k R] [Ring L] [Algebra k L]
    (m : Meter k L) [m.Regular] [m.Carries m.height]
    (ρ : R →ₐ[k] L)

private lemma price_pair (h : ∀ x, m.rat (ρ x)) (u : Rˣ) :
    Tendsto (fun n : ℕ => m.height (ρ ((u:R)^n)) / n) atTop
      (𝓝 ((Reading.fixed ρ).price m (Trop.pair k (u:R)))) := by
  have r : (Reading.fixed ρ).OK m := Reading.ok_fixed h
  rw [r.price_eq]
  have hu : (u : R) ∈ (Reading.fixed ρ).denom :=
    fun _ => u.isUnit.map _
  simpa only [Reading.cost_fixed] using r.tendsto_pow_beta m.height hu

end

namespace Colors.Valid

variable (c : C.Valid)
include c

private lemma actor_rat (b : X.Actor) (i) (x) : (C.meter i).rat (b.act x) :=
  c.rat i (b.rat _)

lemma fee_pair (b : X.Actor) (i) (u : b.Rˣ) :
    Tendsto (fun n : ℕ => (C.score i).height (b.act ((u:b.R)^n)) / n) atTop
      (𝓝 (C.fee b i (Trop.pair k (u:b.R)))) := by
  let := c.regular i
  let := c.carries i
  exact price_pair _ _ (c.actor_rat b i) u

lemma fee_total (h : X.Law) (b : X.Actor) : ∑ i, C.fee b i = b.price := by
  let := h.regular
  let := h.carries
  apply Trop.Price.ext
  refine b.good.unique _ _ fun u => ?_
  rw [Trop.Price.sum_apply]
  apply tendsto_nhds_unique _ (price_pair X.meter b.act b.rat u)
  refine (tendsto_finsetSum _ fun i _ => c.fee_pair b i u).congr fun _ => ?_
  rw [← Finset.sum_div, ← c.total (b.rat _)]
  rfl

lemma fee_comp {a b : X.Actor} (e : a.Over b) (i) :
    (C.fee b i).comap e.f.hom = C.fee a i := by
  let := c.play i
  obtain ⟨p,h⟩ := e.compat
  apply Trop.Price.ext
  refine a.good.unique _ _ fun u => ?_
  rw [Trop.Price.comap_apply,Trop.map_pair]
  let w := Units.map e.f.hom.toMonoidHom u
  apply tendsto_nhds_unique _ (c.fee_pair a i u)
  refine (c.fee_pair b i w).congr fun _ => ?_
  rw [show (w:b.R) = e.f u from rfl, ← map_pow, h,
    ((C.score i).pres_move p).height (c.actor_rat a i _), mul_one]

variable [Points k] [Points.HeightAPI k]

lemma q_fee (b : X.Actor) (i) :
    (C.fee b i).q (R := b.R) = (Reading.fixed b.act).q (C.meter i) := by
  let := c.regular i
  let := c.carries i
  exact ((Reading.ok_fixed (c.actor_rat b i)).q_eq_price b.good).symm

lemma q_includes {m : Metering K} (v : m.Valid) (h : X.Law)
    {b : X.Actor} {j} {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] K.R} {f}
    (u : Includes b j ρ f) (i) (x : Phi R) :
    (C.fee b i).q (Phi.map f x) =
      if i = j then (Reading.fixed ρ).q K.meter x else 0 := by
  let := c.play i
  let := c.regular i
  let := c.carries i
  let := v.play
  let := v.regular
  let : K.meter.Carries K.meter.height := v.total
  rw [c.q_fee, ← (Reading.ok_fixed (c.actor_rat b i)).q_hom]
  let g := b.act.comp f.hom
  have hg y : (C.meter i).rat (g y) := c.actor_rat b i _
  have hr y : K.meter.rat (ρ y) := u.1 y
  rw [show (if i = j then _ else (0 : ℝ)) =
    (if i = j then 1 else 0) * (Reading.fixed ρ).q K.meter x by split <;> simp]
  refine Reading.Scales.q (Reading.ok_fixed hg) (Reading.ok_fixed hr) ?_ x
  refine Reading.scales_fixed hg hr (by split <;> simp) 0 fun x y hy hy' => ?_
  obtain ⟨p,hp⟩ := u.2
  change ∀ x, g x = _ at hp
  have e := Ring.mul_inverse_cancel _ hy'
  have hiy := (K.s.inverse e (Ring.inverse_mul_cancel _ hy')).rat (hr y)
  have hiy' : Ring.inverse (g y) = X.d.move p (X.axis j (Ring.inverse (ρ y))) := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hy) ?_
    rw [hp, ← map_mul, ← h.axis_mul j (hr _) hiy, e]
    have e1 : X.axis j 1 = 1 := by simpa using h.axis_smul j 1
    rw [e1,map_one]
  rw [hiy',hp x, ← map_mul, ← h.axis_mul j (hr _) hiy]
  have hrat := K.s.mul.rat (hr x) hiy
  change |(C.score i).height _ - _ * K.s.height _| ≤ 0
  rw [((C.score i).pres_move p).height (c.rat i (h.axis_rat j hrat)),mul_one,
    c.axis i j hrat]
  split <;> simp

end Colors.Valid

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
