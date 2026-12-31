module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing
public import OAI.CategoryTheory.Langlands.ReductionTensor

/-!
# Rectangle of coupons

An exact Cartesian rectangle in generic cuts, with product accounts.
Projections can be many-to-many.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : I → Type*}
  {x : Capsule C X} {y : Capsule C Y} {z : Capsule C Z}
  {S : Set (Σ i, X i)} {T : Set (Σ i, Y i)} {R : Set (Σ i, Z i)}
  {e : Aerial.Pairing x.aerial y.aerial z.aerial}

def PairCut (e : Aerial.Pairing x.aerial y.aerial z.aerial)
    (i) (a : X i) (b : Y i) (c : Z i) :=
  ((gen (C i)).iso (e.iso i)).sub
    ((x.cut i a).tensor (Y := gen (C i) (y.bundle i)) (y.cut i b)) = z.cut i c

structure Rectangle (x : Capsule C X) (y : Capsule C Y) (z : Capsule C Z) (U : UFrame I)
    (e : Aerial.Pairing x.aerial y.aerial z.aerial)
    (S : Set (Σ i, X i)) (T : Set (Σ i, Y i)) (R : Set (Σ i, Z i)) : Prop where
  mass : ∀ᶠ i in U.f, z.mass i = x.mass i * y.mass i
  split : ∀ᶠ i in U.f, ∀ c, ⟨i, c⟩ ∈ R →
    ∃ a b, ⟨i, a⟩ ∈ S ∧ ⟨i, b⟩ ∈ T ∧ PairCut e i a b c
  pair : ∀ᶠ i in U.f, ∀ a b, ⟨i, a⟩ ∈ S → ⟨i, b⟩ ∈ T →
    ∃ c, ⟨i, c⟩ ∈ R ∧ PairCut e i a b c

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
