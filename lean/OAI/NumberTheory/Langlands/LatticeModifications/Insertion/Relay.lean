module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Terms

/-!
# One stock delivers prices

Asymptotic input condition: the stock (`Take`) comes from a
uniform Micro (its values tend fast), with raw terms delivered at
tolls small compared to the viewport. No source or reserve needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type*} {U : UFrame I}
    (r : Station I l y) (A : Badges)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, SemTensor (C i)]
    (D : ∀ i, Vox R p (C i))

open Rates

/-- Asymptotic stock payment condition. -/
structure Relay (v : Viewport U) (H : ℝ)
    (T : Take) (m : I → Micro)
    (claim : (Σ i, r.poses A i) → ℝ → ℝ → Prop) : Prop where
  sub : T.badges ⊆ A
  fast : Tendsto (fun i => (m i).M) U.f atTop
  uniform : ∀ᶠ i in U.f, T.Uniform (r.lens i) (m i)
  handles (δ : ℝ) : 0 < δ → ∀ᶠ i in U.f, ∃ W u,
    v.width i * H ≤ W ∧ W ≤ v.W i ∧
    0 ≤ u ∧ super (m i) * u ≤ δ * v.width i ∧
    let stock := T.stock r.x (m i)
    Terms (fun X => stock.ticket (D i) W
        (T.songs r.x (m i) (r.s i) X (fun _ h => Finset.mem_image_of_mem _ (sub h))))
      (v.width i) W stock.target (stock.toll u) (fun X => claim ⟨i, X⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
