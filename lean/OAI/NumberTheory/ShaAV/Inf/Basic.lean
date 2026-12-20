module

public import OAI.NumberTheory.ShaAV.Inf.Aug
public import OAI.NumberTheory.ShaAV.PV.Basic

/-!
# Infinitesimal points in homogeneous coordinates

For a projective variety `X : PV` we will evaluate regular functions and sections
on infinitesimal points. Rings of multivariate formal power series are our
main example of a supporting ring; coefficients of evaluations encode jets.

We normalize an infinitesimal point using the *residual* leading coordinate of
the point, matching our normalization on complex points. Earlier coordinates
need not vanish in the supporting ring: they merely have residue zero.

-/

@[expose] public section
noncomputable section

namespace SAV.PV

/-- Points valued in a local algebra: lifts of complex points satisfying the same
homogeneous relations. -/
structure Inf (X : PV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] where
  base : X
  coord : X.ι → R
  reduce (i : X.ι) : Aug.res (coord i) = X.coord base i
  norm : coord (X.lead base) = 1
  vanish : ∀ {d : ℕ} {p : MvPolynomial X.ι ℂ}, p.IsHomogeneous d →
    (∀ x, p.eval (X.coord x) = 0) → MvPolynomial.aeval coord p = 0

attribute [simp] Inf.reduce Inf.norm

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

namespace Inf

@[ext] theorem ext {p q : X.Inf R} (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← reduce, ← reduce, h])
  have hc := funext h
  cases p; cases q
  cases hb; cases hc; rfl

variable (p : X.Inf R)

/-- Affine coordinates on `X.coord _ i ≠ 0`. -/
def aff (i j : X.ι) : R := p.coord j * Ring.inverse (p.coord i)

lemma unit_coord {i : X.ι} (hi : X.coord p.base i ≠ 0) : IsUnit (p.coord i) :=
  Aug.unit (by rwa [reduce])

@[simp] lemma aff_lead (j : X.ι) : p.aff (X.lead p.base) j = p.coord j := by
  simp [aff]

/-- Apply a ℂ-algebra homomorphism (automatically local). -/
def map (f : R →ₐ[ℂ] S) : X.Inf S where
  base := p.base
  coord := fun i => f (p.coord i)
  reduce i := by simp
  norm := by simp
  vanish h h' := by rw [← MvPolynomial.comp_aeval_apply, p.vanish h h', map_zero]

@[simp] lemma map_base (f : R →ₐ[ℂ] S) : (p.map f).base = p.base := rfl
@[simp] lemma map_coord (f : R →ₐ[ℂ] S) (i : X.ι) : (p.map f).coord i = f (p.coord i) := rfl

@[simp] lemma map_aff (f : R →ₐ[ℂ] S) (i j : X.ι) : (p.map f).aff i j = f (p.aff i j) := by
  simp [aff, Aug.map_inverse]

@[simp] lemma map_id : p.map (.id ℂ R) = p := ext fun _ => rfl

lemma map_map {T : Type*} [CommRing T] [Algebra ℂ T] [Aug T]
    (f : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] T) : (p.map f).map g = p.map (g.comp f) :=
  ext fun _ => rfl

/-- A polynomial-fraction representation, valid on `q ≠ 0`, with identity on all points. -/
def IsFraction (X : PV) (x : X) (f : X → ℂ) (pq : MvPolynomial X.ι ℂ × MvPolynomial X.ι ℂ) :
    Prop :=
  (∃ d, pq.1.IsHomogeneous d ∧ pq.2.IsHomogeneous d) ∧
    X.ev pq.2 x ≠ 0 ∧ X.ev pq.2 * f = X.ev pq.1

open Classical in
/-- Evaluate a regular function, using homogeneous fractions at the base point.
On a function which is not regular there, this is just evaluation at the base. -/
def eval (f : X → ℂ) : R :=
  if h : ∃ pq, IsFraction X p.base f pq then
    MvPolynomial.aeval p.coord h.choose.1 * Ring.inverse (MvPolynomial.aeval p.coord h.choose.2)
  else algebraMap ℂ R (f p.base)

/-- Evaluate a homogeneous form at the normalized coordinates. Via `eval` so this
also works for a section given locally. -/
def form (d : ℕ) (f : X → ℂ) : R :=
  p.eval (fun x => f x / X.coord x (X.lead p.base) ^ d)

end Inf

def liftComplex (X : PV) (x : X) : X.Inf ℂ where
  base := x
  coord := X.coord x
  reduce _ := rfl
  norm := (X.normalized x).choose_spec.1
  vanish _ h := by simpa using h x

/-- Lift a point as a constant. -/
def lift (X : PV) (x : X) : X.Inf R :=
  (X.liftComplex x).map (Algebra.ofId ℂ R)

@[simp] lemma lift_base (x : X) : (X.lift x : X.Inf R).base = x := rfl

@[simp] lemma lift_coord (x : X) (i : X.ι) :
    (X.lift x : X.Inf R).coord i = algebraMap ℂ R (X.coord x i) := rfl

@[simp] lemma lift_map (x : X) (f : R →ₐ[ℂ] S) : (X.lift x).map f = X.lift x :=
  Inf.ext fun i => f.commutes (X.coord x i)

end SAV.PV
