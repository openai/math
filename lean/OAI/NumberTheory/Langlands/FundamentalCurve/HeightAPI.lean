module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price
public import OAI.NumberTheory.Langlands.RatPSDBasic
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Elliptic heights and theta lift properties — interface

For the intended elliptic point data we will need:
* existence of flat coordinates given a fresh element or many units;
* quadraticity of theta lifts modulo principal terms; and
* induced quadratic heights at tropical prices.

References: `fc:fm:q`, `fc:fm:sound`, `fc:fm:reverse`, `fc:standard:bills`,
`fc:pairing:directed` in Paper 2.

For heights we assume `ManyUnits` on the ring: any tuple generating the unit
ideal has unit Vandermonde combinations for infinitely many scalars. For
quadraticity of theta lifts we allow a weaker hypothesis of a unit Vandermonde
combination using a parameter from the ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory Forms

/-- Condition ruling out nontrivial line bundles regardless of base field:
a primitive polynomial takes at least one unit value. -/
def Forms.IsFlatRing (R : Type) [CommRing R] : Prop :=
  ∀ (n : ℕ) (u : Fin n → R), Ideal.span (Set.range u) = ⊤ →
    ∃ x : R, IsUnit (∑ i, x ^ i.val * u i)

lemma Trop.ManyUnits.isFlatRing {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (h : Trop.ManyUnits k R) : IsFlatRing R := by
  intro n u hu
  obtain ⟨x, hx⟩ := (h n u hu).nonempty
  refine ⟨algebraMap k R x, ?_⟩
  simp only [← map_pow, ← Algebra.smul_def]
  exact hx

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}

namespace Forms

/-- Substitution parameter for a unit test on primitive polynomials. -/
def FreshUnit (f : R ⟶ S) (x : S) : Prop :=
  ∀ (n : ℕ) (u : Fin n → R), Ideal.span (Set.range u) = ⊤ →
    IsUnit (∑ i, x ^ i.val * f (u i))

namespace Phi

instance : Quarter (Phi R) where
  turn := i
  turn_turn := i_i

lemma of_i (q : RatPSD (Phi R)) [q.TurnInvariant] (p : Phi R) :
    q.of (i p) = Complex.I • q.of p := q.of_turn p

/-- Characterization of the principal-quotient pairing. -/
structure PicSpec
    (b : Phi R →ₗ[ℚ] Phi R →ₗ[ℚ] (Trop k R ⧸ Trop.principals k R)) : Prop where
  comm (p p') : b p p' = b p' p
  lift {p D} : Lift p D → b p p = (Trop.principals k R).mkQ D
  i_self (p) : b (i p) (i p) = b p p

open Classical in
variable (R) in
/-- Principal-quotient pairing, defined of interest for `IsFlatRing R`. -/
def picBil : Phi R →ₗ[ℚ] Phi R →ₗ[ℚ] (Trop k R ⧸ Trop.principals k R) :=
  if h : ∃ b, PicSpec (R := R) b then h.choose else 0

end Phi
end Forms

open Classical in
/-- PSD height at a price. Use with bundled `R` and `ManyUnits`. -/
def Trop.Price.q (a : Trop.Price k R) : RatPSD (Phi R) :=
  if h : ∃ q : RatPSD (Phi R), q.TurnInvariant ∧ ∀ p D, Phi.Lift p D → q p = a D then h.choose else 0

instance (a : Trop.Price k R) : a.q.TurnInvariant := by
  unfold Trop.Price.q
  split
  next h => exact h.choose_spec.1
  next => infer_instance

namespace Forms

/-- Elliptic height properties. -/
class Points.HeightAPI (k : Type) [Field k] [Points k] : Prop where
  fresh_coord' {R S : CommAlgCat.{0} k} {f : R ⟶ S} {x : S}
      (hx : FreshUnit f x) (hx' : FreshUnit f (x+1)) (p : Phi R) :
    ∃ d : ℕ, 0 < d ∧ ∃ D, (BillAtom.theta k).Term f (d • p) D ∧
      ∃ v : Sˣ, |D - Trop.pair k (v : S)| ≤ Trop.pair k x
  unit_coord' {R : CommAlgCat.{0} k} (h : Trop.ManyUnits k R) (p : Phi R) :
    ∃ d : ℕ, 0 < d ∧ ∃ u, (BillAtom.theta k).Coord (𝟙 _) (d • p) u ∧
      u none = 1 ∧ ∀ i, IsUnit (u i)
  exists_lift' {R : CommAlgCat.{0} k} (h : IsFlatRing R) (p : Phi R) : ∃ D, Phi.Lift p D
  pic_spec' {R : CommAlgCat.{0} k} (h : IsFlatRing R) : Phi.PicSpec (Phi.picBil R)
  q_lift' {R : CommAlgCat.{0} k} (a : Trop.Price k R) (h : Trop.ManyUnits k R)
      {p D} : Phi.Lift p D → a.q p = a D
  q_i' {R : CommAlgCat.{0} k} (a : Trop.Price k R) (h : Trop.ManyUnits k R)
      (p) : a.q (Phi.i p) = a.q p
  term_bound' {n} (b : BillAtom k n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : CommAlgCat.{0} k} (a : Trop.Price k R), Trop.ManyUnits k R →
      ∀ {p D}, b.Term (𝟙 _) p D → a.q p ≤ C * a D
  q_lcq_le' {R : CommAlgCat.{0} k} (a : Trop.Price k R) (h : Trop.ManyUnits k R)
      (z : LCQ R) (p : Phi R) : a.q (z • p) ≤ ‖z‖ ^ 2 * a.q p

variable [Points.HeightAPI k]

namespace Phi

lemma fresh_coord {f : R ⟶ S} {x : S} (hx : FreshUnit f x) (hx' : FreshUnit f (x+1)) (p : Phi R) :
    ∃ d : ℕ, 0 < d ∧ ∃ D, (BillAtom.theta k).Term f (d • p) D ∧
      ∃ v : Sˣ, |D - Trop.pair k (v : S)| ≤ Trop.pair k x :=
  Points.HeightAPI.fresh_coord' hx hx' p

lemma unit_coord (h : Trop.ManyUnits k R) (p : Phi R) :
    ∃ d : ℕ, 0 < d ∧ ∃ u, (BillAtom.theta k).Coord (𝟙 _) (d • p) u ∧
      u none = 1 ∧ ∀ i, IsUnit (u i) :=
  Points.HeightAPI.unit_coord' h p

lemma exists_lift (h : IsFlatRing R) (p : Phi R) : ∃ D, Lift p D :=
  Points.HeightAPI.exists_lift' h p

lemma pic_spec (h : IsFlatRing R) : PicSpec (picBil R) :=
  Points.HeightAPI.pic_spec' h

lemma pic_comm (h : IsFlatRing R) (p p') : picBil R p p' = picBil R p' p :=
  (pic_spec h).comm _ _

lemma pic_lift (h : IsFlatRing R) {p D} (hD : Lift p D) :
    picBil R p p = (Trop.principals k R).mkQ D := (pic_spec h).lift hD

end Phi

lemma BillAtom.term_bound {n} (b : BillAtom k n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : CommAlgCat.{0} k} (a : Trop.Price k R), Trop.ManyUnits k R →
      ∀ {p D}, b.Term (𝟙 _) p D → a.q p ≤ C * a D :=
  Points.HeightAPI.term_bound' _

end Forms

namespace Trop.Price

variable [Points.HeightAPI k]

lemma q_lift (a : Price k R) (h : ManyUnits k R) {p D} (hD : Phi.Lift p D) :
    a.q p = a D := Points.HeightAPI.q_lift' _ h hD

lemma q_i (a : Price k R) (h : ManyUnits k R) (p) : a.q (Phi.i p) = a.q p :=
  Points.HeightAPI.q_i' _ h _

lemma q_lcq_le (a : Price k R) (h : ManyUnits k R) (z : LCQ R) (p : Phi R) :
    a.q (z • p) ≤ ‖z‖ ^ 2 * a.q p := Points.HeightAPI.q_lcq_le' _ h _ _

lemma q_comap (a : Price k S) (hR : ManyUnits k R) (hS : ManyUnits k S)
    (f : R ⟶ S) (p : Phi R) :
    (a.comap f.hom).q p = a.q (Phi.map f p) := by
  obtain ⟨D, hD⟩ := Phi.exists_lift hR.isFlatRing p
  rw [q_lift _ hR hD, q_lift _ hS (hD.map f), comap_apply]

end Trop.Price

end OAI.NumberTheory.Langlands.FundamentalCurve
