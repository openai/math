module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Detects
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

/-!
# Anchors and weight detection

A grade is represented by a rational action ρ of a commutative algebra.
Assume its domain has many units, and that at least one copy of the unary
chart in each leg realizes (via ρ) the expected axis action, up to row
movement. The signature `Detection` gives a simultaneous isometric
embedding of all the harmonic summands at this grade, satisfying the
weight bound, and approximable by representatives along *any* such copy.

This formulation allows propagation over finite sequences of positive
primitive splittings using fresh rows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory Filter Topology
open FundamentalCurve Forms Pairing

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

/-- Total price at a grade. -/
abbrev price {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] X.d.R) : Trop.Price k R :=
  (Reading.fixed ρ).price X.meter

/-- Agreement with a copy of the unary chart in leg i. -/
def Tracks {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] X.d.R)
    (i : Fin n) (f : K.A (K.ord 1) ⟶ R) : Prop :=
  ∃ p : X.P.Move, ∀ x,
    ρ (f x) = X.d.move p (X.axis i (K.eval _ 1 x))

variable [Points k] (m : Metering K)
attribute [local instance low] InnerProductSpace.complexToReal

/-- Physical anchor data in this grade. -/
structure Anchor {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] X.d.R) where
  j : K.V n →ₗᵢ[ℝ] (X.price ρ).q.H
  detects : Detects K.H.quat (X.price ρ) j.toContinuousLinearMap
  dist_eq {i f} (hf : X.Tracks ρ i f) (x v) :
    dist ((X.price ρ).q.of (Phi.map f x)) (j (Legs.single ℝ i v)) =
      dist ((m.marking _).put x) ((m.marking _).embed v)

/-- Signature for weight detection among axis readings. -/
def Detection : Prop :=
  ∀ {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] X.d.R), (∀ x, X.s.rat (ρ x)) →
    Trop.ManyUnits k R → (∀ i, ∃ f, X.Tracks ρ i f) →
    Nonempty (X.Anchor m ρ)

variable {X m} {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R}

theorem Anchor.tendsto (a : X.Anchor m ρ)
    {i f} (hf : X.Tracks ρ i f)
    {I : Type*} {l : Filter I} {x : I → Phi (K.A (K.ord 1))} {v : K.H}
    (hx : Tendsto (fun b => (m.marking _).put (x b)) l (𝓝 ((m.marking _).embed v))) :
    Tendsto (fun b => (X.price ρ).q.of (Phi.map f (x b))) l (𝓝 (a.j (Legs.single ℝ i v))) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  simpa only [a.dist_eq hf] using hx

omit [Points k] in
theorem Law.chart_map (h : X.Law) (v : K.Valid) (i : Fin n)
    (r : K.g.Plan (((K.ord n).c.coord i).toOne)) (x : K.A (K.ord 1)) :
    X.chart (K.g.map r x) =
      X.d.move (X.relabel ((K.g.subst _).wireMove r)) (X.axis i (K.eval _ 1 x)) := by
  let := v.play
  change X.read ((K.g.stage _).toBackdrop (K.g.map r x)) = _
  refine h.axis_eval_move i _ (v.strict _ _ _) ?_
  intro z
  change K.g.read z (K.g.map r x) = _
  rw [K.g.read_map]
  refine congrArg _ ?_
  let u := (((K.ord n).c.coord i).toOne)
  change K.g.read (u.act z) x = _
  have e : u.act z = fun _ => 1 * z i := by
    funext j
    simp [u, Context.Subst.act]
  rw [e]
  exact (v.op.read x).equivariant 1 (z i)

omit [Points k] in
/-- Recognize a tracking copy by any leg record. -/
theorem Law.tracks (h : X.Law) (v : K.Valid)
    {i : Fin n} (r : K.g.Plan (((K.ord n).c.coord i).toOne))
    {f : K.A (K.ord 1) ⟶ R}
    (hf : ∀ x, ρ (f x) = X.chart (K.g.map r x)) :
    X.Tracks ρ i f :=
  ⟨_, fun x => (hf x).trans (h.chart_map v i r x)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
