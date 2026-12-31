module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Jet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mission

/-!
# Passive seam

Syntax for factoring a point job through an active job and
passive lining. Every large-job lot factors; every small-job
lot can be enlarged using a sufficiently rich passive list.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

variable [GenericKit.{0}]

namespace PointJob

open CategoryTheory.Langlands

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

def stitched {A B W : FB C} (m : IsoA (A ⊗ₒ B) W) (x : Sb (gen C A)) (y : Sb (gen C B)) :
    Sb (gen C W) :=
  ((gen C).iso m).sub (x.tensor y)

end

variable {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {A B W : ∀ i, FB (C i)}

structure Overcoat (P : PointJob C A) (Q : PointJob C W)
    (U : UFrame I) (m : ∀ i, IsoA (A i ⊗ₒ B i) (W i)) (e : I → ℝ) : Prop where
  positive : P.Positive U
  positive' : Q.Positive U
  extra i : 0 < e i
  units : ∀ᶠ i in U.f, Q.unit i = P.unit i * e i
  forecast : Q.r = P.r
  coat : ∃ k > (0 : ℝ), ∀ᶠ i in U.f, ∀ D > 0,
    (∀ x ∈ P.box i D, rk x ≤ k * P.mass i) ∧
      (∀ z ∈ Q.box i D, ∃ x ∈ P.box i D, ∃ y,
        stitched (m i) x y = z ∧
        P.mass i * rk y ≤ k * Q.mass i)
  fill {δ : ℝ} : 0 < δ → δ < 1 →
    ∃ k > (0 : ℝ), ∀ᶠ i in U.f, ∀ D > 0, ∀ x ∈ P.box i D,
      ∃ s : Finset (Sb (gen (C i) (B i))),
        (∀ y ∈ s, stitched (m i) x y ∈ Q.box i D) ∧
        s.card * Q.mass i ≤ k * P.mass i * e i ∧
        ∀ H : ℝ, 0 < H → (1-δ) * e i * H ≤ rk (bid H s)

end PointJob

/-- How to turn a small word into a big one, with desired passive rank. -/
structure Hinge {N : Ac.{0}} [Tensor N] (a w : N) where
  wing : N
  merge : IsoA (a ⊗ₒ wing) w
  fee : ℝ
  pos : 0 < fee


def Outpost.seam {B : Backdrop} (o : Outpost B) {a w : B.N} (g : Hinge a w) :
    IsoA (o.cast a ⊗ₒ o.cast g.wing) (o.cast w) :=
  (o.cast.mul ..).trans (o.cast.iso g.merge)

end OAI.NumberTheory.Langlands.LatticeModifications
