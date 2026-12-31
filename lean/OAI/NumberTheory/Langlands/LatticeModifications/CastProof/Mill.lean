module

public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Flourishes.Flourish
public import OAI.NumberTheory.Langlands.AG.ChowSupport
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.Bund

/-!
# The Chow input to the board induction
-/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open AG
open Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [Biv (Space k)]

/-- Localization, homotopy, and invariance under perfect equivalence,
in a convenient combined form for counting generators. -/
structure Mill : Prop where
  empty {X D : Space k} [Good X] (f : X ⟶ D) {lo hi : ℤ} :
    IsEmpty X.Pt → Flourishes f lo hi 0
  model (X : Space k) [Good X] :
    ∃ (Z : Space k) (m : Z ⟶ X), PerfectEquiv p m ∧ PerfectLocal p Z ∧ Good Z
  invariant {Y X D : Space k} [Good Y] [Good X] {m : Y ⟶ X} {f : X ⟶ D}
      {lo hi : ℤ} {n : ℕ} :
    PerfectEquiv p m → (Flourishes (m ≫ f) lo hi n ↔ Flourishes f lo hi n)
  bundle {X D : Space k} [Good X] {E : QC X} {r : ℕ} {f : X ⟶ D}
      {lo hi : ℤ} {n : ℕ} (he : E.HasRank r) :
    Flourishes f lo hi n →
    ∃ _ : Good (E.total.perfection p),
      Flourishes (perfection.proj p _ ≫ E.totalProj ≫ f) (lo+r) (hi+r) n
  stratify {X D : Space k} [Good X] {f : X ⟶ D} {lo hi : ℤ}
      {I : Type} [Fintype I] [LinearOrder I] {n : I → ℕ}
      (U S : I → Set X.Pt) (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
      (first : ∀ i x, x ∈ S i ↔ x ∈ U i ∧ ∀ j < i, x ∉ U j)
      (cells : ∀ (i : I) [Good (locus (S i))], Flourishes (locus.incl (S i) ≫ f) lo hi (n i)) :
    Flourishes f lo hi (∑ i, n i)

end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
