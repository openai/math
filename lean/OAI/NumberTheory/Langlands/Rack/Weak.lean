module

public import OAI.NumberTheory.Langlands.Rack.Defs
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Criterion for joint tests: quadratic Jensen on a generating class

Using a basic-closed family that has enough constants to generate
the completed LMS, it suffices to know Jensen for squared distances
to split origin rays. This gives projected rank tests and yields
joint tests by generation. See `Weak.Project`, `Derive`.
-/

public section

namespace OAI.NumberTheory.Langlands.Rack.Weak

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {Ω : Type*} (J : JensenTest Ω)
  {A : Row C}

/-- Harmonic defect of rank. -/
@[expose] noncomputable def deflect (x : Ω → S A) :=
  J.source (fun s => rk (x s)) - rk (x J.center)

/-- Generators admitting weak closure. -/
structure Basis (g : Gens S Ω) : Prop where
  scalar (A : Row C) {f} (hf : f ∈ J.h) : (fun s => shift (0 : S A) (f s)) ∈ g A
  sum {A B : Row C} {x y} (hx : x ∈ g A) (hy : y ∈ g B) (h : A.Same B) :
    (fun s => S.sum h (x s) (y s)) ∈ g h.sum
  mul {A B : Row C} {x y} (hx : x ∈ g A) (hy : y ∈ g B) :
    (fun s => S.mul (x s) (y s)) ∈ g (A * B)
  generates : S.Generates (fun {A} z => (fun _ => z) ∈ g A)
  bounded {A : Row C} {x} : x ∈ g A → HasBound x
  defect {A : Row C} {x} : x ∈ g A → deflect J x = 0

/-- Squared-distance test against negative split rays. -/
@[expose] def Quadratic (x : Ω → S A) : Prop :=
  ∀ {B D} (h : Row.Same B D) (e : A.Iso h.sum) (t : ℝ),
    let z := S.sum h (shift 0 (-t)) 0
    dist (S.act e (x J.center)) z ^ 2 ≤ J.source (fun s => dist (S.act e (x s)) z ^ 2)

end OAI.NumberTheory.Langlands.Rack.Weak

namespace OAI.NumberTheory.Langlands.Rack

class QuadraticAPI : Prop where
  joint {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {Ω : Type} {J : JensenTest Ω}
    {g : Gens S Ω} (b : Weak.Basis J g) (q : ∀ {A x}, x ∈ g A → Weak.Quadratic J x) :
    Joint J S g

end OAI.NumberTheory.Langlands.Rack
