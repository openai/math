module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Face
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView

/-!
# Horizon testing

A gate having depth on a patch, uniformly when a particular leg is
active, allows a long-window test on the background. This input to the
clock argument works readily at all legs: we don't need a specialization
rule for the new wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open FundamentalCurve Pairing Forms

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

structure Horizon : Prop where
  sylvester : X.s.Sylvester
  dawn {R : Type} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] BG K n)
    {r : Gauge R} (hr : ∀ a, r a = X.s.rank (X.read (ρ a)))
    (i : Fin n)
    {g : R} {U : Set K.G.Pt} (ho : IsOpen U) (hne : U.Nonempty)
    {δ : ℝ} (hd : 0 < δ)
    (hg : ∀ z : K.Pose n, z i = 1 → ∀ p ∈ U,
      (δ : EReal) ≤ K.s.depth (K.arena.inc p) (atPose K z (ρ g))) : Dawn r g

variable [Scores.Play X.d X.s] {R : Type} [CommRing R] [Algebra k R]

/-- Rank of an action, as a gauge. -/
def gauge (ρ : R →ₐ[k] X.d.R) : Gauge R where
  toFun x := X.s.rank (ρ x)
  zero := X.s.rank_eq_zero.mpr (map_zero ρ)
  add x y := by rw [map_add]; exact X.s.rank_add ..
  mul x y := by rw [map_mul]; exact X.s.mul.rank_right ..

theorem gauge_apply (ρ : R →ₐ[k] X.d.R) (x) :
    X.gauge ρ x = X.s.rank (ρ x) := rfl

variable {X}

/-- The rank gauge is strong. -/
theorem Horizon.strong (h : X.Horizon) (ρ : R →ₐ[k] X.d.R) :
    (X.gauge ρ).Strong := by
  have := h.sylvester
  intro x y z
  simp only [gauge_apply, map_mul]
  rw [add_comm, add_comm _ (X.s.rank (ρ x))]
  exact X.s.sylvester ..

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
