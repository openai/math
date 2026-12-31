module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic

/-!
# Cost polynomials

The letters are width directions (Kronecker lifts), and the last
letter is an order direction, in relaxation coordinates. Independent
of depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open MvPolynomial

structure Regalia (ι : Type) where
  poly : MvPolynomial (Option ι) ℚ

namespace Regalia

variable {ι : Type} (p : Regalia ι)
  {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

open Classical in
def kronecker (i j : ι) : ℝ := if j = i then 1 else 0

def normal (x : ι → A) (d : A) : A := aeval (fun | some i => x i | none => d) p.poly

lemma map_normal (x : ι → A) (f : A →+* B) (d : A) :
    f (p.normal x d) = p.normal (f ∘ x) (f d) := by
  unfold normal
  rw [map_aeval, show f.comp (algebraMap ℚ A) = algebraMap ℚ B from Subsingleton.elim ..,
    aeval_def]
  refine congrArg (fun v => eval₂ _ v p.poly) ?_
  funext i
  cases i <;> rfl

def Homog (m : ℕ) := p.poly.IsHomogeneous m

def Monic (m : ℕ) := p.normal 0 (X () : MvPolynomial Unit ℚ) = (-X ()) ^ m

variable {p} {m : ℕ}

lemma Monic.normal_empty (h : p.Monic m) (d : A) :
    p.normal (0 : ι → A) d = (-d)^m := by
  have a := congrArg (aeval (R:=ℚ) fun _ => d).toRingHom h
  rw [p.map_normal] at a
  simpa [Function.comp_def] using! a


lemma Homog.homogeneous_normal {σ : Type*} (hp : p.Homog m)
    (x : ι → MvPolynomial σ A) (hx : ∀ i, (x i).IsHomogeneous 1)
    (d) (hd : d.IsHomogeneous 1) :
    (p.normal x d).IsHomogeneous m := by
  rw [← one_mul m,normal]
  exact IsHomogeneous.aeval hp _ (by rintro (_|i); exact hd; exact hx i)

end Regalia
end OAI.NumberTheory.Langlands.LatticeModifications
