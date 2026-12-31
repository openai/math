module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Neutral
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Paired bounds -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Filter

variable {ι : Type} {R : ι → Type} [∀ i, NormedCommRing (R i)]
variable {l : Filter ι}
variable [∀ i, IsUltrametricDist (R i)]
variable {x y z w : ∀ i, R i}

lemma Slight.mul_sub (hz : Mild l z) (hw : Mild l w)
    (h : Slight l (x-z)) (k : Slight l (y-w)) : Slight l (x*y-z*w) := by
  rw [show x*y-z*w = (x-z)*y+(y-w)*z by ring]
  exact (h.mul (hw.of_sub k.mild)).add (k.mul hz)

open MvPolynomial

variable {k σ : Type} [CommRing k]

lemma Slight.mv_poly (f g : MvPolynomial σ k →+* (∀ i, R i))
    (hg : ∀ p, Mild l (g p))
    (hc : ∀ a, f (C a) = g (C a)) (hx : ∀ i, Slight l (f (X i) - g (X i)))
    (p : MvPolynomial σ k) :
    Slight l (f p - g p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [hc]
      exact .of_zero (.of_forall fun _ => by simp)
  | add _ _ ih ik =>
      rw [map_add,map_add,add_sub_add_comm]
      exact ih.add ik
  | mul_X _ _ ih =>
      rw [map_mul,map_mul]
      exact ih.mul_sub (hg _) (hg _) (hx _)

lemma Slight.span {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (f g : B →+* (∀ i, R i)) (hg : ∀ b, Mild l (g b))
    (base : ∀ a, Slight l (f (algebraMap A B a) - g (algebraMap A B a)))
    {s : Set B} (seed : ∀ b ∈ s, Slight l (f b - g b))
    (b) (hb : b ∈ Submodule.span A s) :
    Slight l (f b - g b) := by
  induction hb using Submodule.span_induction with
  | mem => exact seed _ ‹_›
  | zero => exact .of_zero (.of_forall fun _ => by simp)
  | add _ _ _ _ ih ik =>
      rw [map_add,map_add,add_sub_add_comm]
      exact ih.add ik
  | smul _ _ _ ih =>
      rw [Algebra.smul_def,map_mul,map_mul]
      exact (base _).mul_sub (hg _) (hg _) ih

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
