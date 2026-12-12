module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SystemRecipe
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.LandsIn
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Actual

/-!
# The cohomology recipe for algebraic cells

Conjugate systems use the same de Rham frame under both complex embeddings.
The étale action uses the comparison to a framed Betti system at the prime 2.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups MumfordTate MumfordTate.Spec AlgebraicGeometry CategoryTheory

/-- The predicate on origins computed using all cells. -/
def CellConjugate {n : Type} [DecidableEq n] [Fintype n]
    (σ : GalC) (K : IntermediateField ℚ ℂ) (X Y : RSys ⊤ HT n) : Prop :=
  ∃ (k : Type), ∃ (_ : Field k), ∃ (s t : k →+* ℂ) (Z : Cell (SchFT k)) (i : ℤ)
    (r : Z.Frames s i n) (q : Z.Frames t i n), LandsIn s K ∧
    σ.toRingHom.comp s = t ∧ r.d = q.d ∧ X = r.arch ⊤ ∧ Y = q.arch ⊤

/-- Every declared conjugation is realized by framed cohomology of a cell. -/
def SystemRecipe.IsAccurate (R : SystemRecipe) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {σ K} {X Y : RSys ⊤ HT n},
    R.conjugate σ K X Y → CellConjugate σ K X Y

/-- The recipe includes conjugates of algebraic pairs with a closed immersion. -/
def SystemRecipe.IncludesClosedPairs (R : SystemRecipe) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {σ : GalC} {K}
    {k : Type} [Field k] {s t : k →+* ℂ} {X Y : SchFT k} {g : Y ⟶ X}
    (_ : IsClosedImmersion g.hom) {i : ℤ}
    (r : (Cell.pair g).Frames s i n) (q : (Cell.pair g).Frames t i n),
    LandsIn s K → σ.toRingHom.comp s = t → r.d = q.d →
    R.conjugate σ K (r.arch ⊤) (q.arch ⊤)

abbrev twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

def CellEtaleAction {n : Type} [DecidableEq n] [Fintype n]
    (σ : GalC) (X : RSys ⊤ HT n) (v : GL n ℚ_[2]) : Prop :=
  ∃ (k : Type), ∃ (_ : Field k), ∃ (s : k →+* ℂ) (h : σ ∈ GalAt s)
    (Z : Cell (SchFT k)) (i : ℤ) (r : Z.Frames s i n),
    X = r.arch ⊤ ∧ v = r.etAt twoPrime ⟨σ, h⟩

def comparisonRecipe : SystemRecipe where
  conjugate := CellConjugate
  action := CellEtaleAction

lemma comparisonRecipe_isAccurate : comparisonRecipe.IsAccurate := by
  intro _ _ _ _ _ _ _ h
  exact h

lemma comparisonRecipe_includesClosedPairs : comparisonRecipe.IncludesClosedPairs := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ r q hs he hd
  exact ⟨_, _, _, _, _, _, r, q, hs, he, hd, rfl, rfl⟩

/-- The recipe uses the actual étale action in a framed cell. -/
def SystemRecipe.UsesCellEtaleAction (R : SystemRecipe) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {σ} {X : RSys ⊤ HT n} {v : GL n ℚ_[2]},
    R.action σ X v → CellEtaleAction σ X v

lemma comparisonRecipe_usesCellEtaleAction : comparisonRecipe.UsesCellEtaleAction := by
  intro _ _ _ _ _ _ h
  exact h

end OAI.NumberTheory.Transcendence.IteratedPeriods
