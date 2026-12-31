module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Anchor
import OAI.Analysis.Langlands.PSquare.SquareHilbert

/-!
# The lower envelope across grades

A continuous tariff on leg tensors detected at every qualifying anchor.
Used in the measurement/stacking argument for the lift theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open Analysis.Langlands

open FundamentalCurve Forms Pairing

variable {k : Type} [Field k] [Points k] {K : Kit k} {n : ℕ}
  (X : Axes K n) (m : Metering K)

attribute [local instance low] InnerProductSpace.complexToReal

/-- A qualifying anchored grade (as in `Detection`). -/
structure Seat where
  R : CommAlgCat.{0} k
  rho : R →ₐ[k] X.d.R
  rat : ∀ x, X.s.rat (rho x)
  many : Trop.ManyUnits k R
  track : ∀ i, ∃ f, X.Tracks rho i f
  anchor : X.Anchor m rho

variable {X m} in
/-- The cost of an ordinary lift, including discrepancy. -/
def Seat.offer (s : X.Seat m) (t : Tens n K.H) (x : Square ℚ (Phi s.R)) (D : Trop k s.R) : ℝ :=
  X.price s.rho |D| +
  ‖PSquare.map s.anchor.j.toContinuousLinearMap t -
    Square.mapP_rat ℝ (X.price s.rho).q.of.toAddMonoidHom x‖

/-- Tariff: infimum over all seats and lifts. -/
def umbra (t : Tens n K.H) : ℝ :=
  sInf {c : ℝ | ∃ (s : X.Seat m), ∃ x D, Phi.SquareLift x D ∧ s.offer t x D = c}

variable {X m} {t : Tens n K.H}

lemma umbra_le (s : X.Seat m) {x D} (h : Phi.SquareLift x D) :
    X.umbra m t ≤ s.offer t x D :=
  csInf_le ⟨0, by
    rintro _ ⟨s,_,_,_,rfl⟩
    exact add_nonneg ((X.price s.rho).nonneg (abs_nonneg _)) (norm_nonneg _)⟩ ⟨s,x,D,h,rfl⟩

variable [Nonempty (X.Seat m)]

lemma le_umbra {r} (h : ∀ (s : X.Seat m) x D, Phi.SquareLift x D → r ≤ s.offer t x D) :
    r ≤ X.umbra m t :=
  le_csInf ⟨_,Classical.ofNonempty,0,0,.zero,rfl⟩ (by
    rintro _ ⟨s,x,D,hx,rfl⟩; exact h s x D hx)

variable (X m)

theorem umbra_detects (t) : ‖wtT K.H.quat t‖ ≤ X.umbra m t :=
  le_umbra fun s _ _ h => s.anchor.detects h t

theorem umbra_lipschitz : LipschitzWith 1 (X.umbra m) := by
  have b (t u) : X.umbra m t - X.umbra m u ≤ dist t u := by
    rw [sub_le_comm]
    refine le_umbra fun s x D h => ?_
    have p := PSquare.isometry_map (f := s.anchor.j.toContinuousLinearMap) s.anchor.j.isometry
    refine (sub_le_sub (umbra_le s h) (p.dist_eq t u).le).trans ?_
    unfold Seat.offer
    rw [add_sub_assoc]
    apply add_le_add le_rfl
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, sub_le_iff_le_add']
    exact dist_triangle ..

  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨b t u, by rw [dist_comm]; exact b u t⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
