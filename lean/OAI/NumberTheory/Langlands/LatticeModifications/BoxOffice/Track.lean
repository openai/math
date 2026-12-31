module

public import OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Score.Elocution
public import OAI.NumberTheory.Langlands.LatticeModifications.Gig

/-!
# Scores with the meaning of still pictures
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {Z : Finset ℕ}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {r : Station I l y} {v : Viewport U} (O : BoxOffice C r v)
  {M : Type*}

def score (strip : ℕ → Stand r.v Z → Prop) (active : M → ℝ) (pic : O.Still M)
    (q : Cue M) (H : ℝ) {K : Type} (A : K → Badges) (f : K → M → ℝ) (a : K → ℝ)
    (hv : ∀ k, O.valid (A k)) :
    Harvest.Score r.v Z M K (fun k => (O.aerial (A k)).Pic v) where
  D k B R t := B.ask r _ v (O.surface _ (hv k)) ((R*t) • 1)
  fee := f
  hi k := pic (A k) (f k + H • active)
  dust k := pic (A k) (f k)
  ap := a
  H := H
  budget := q.budget
  band n B m := strip n B ∧ active m = 1

def Scores (strip : ℕ → Stand r.v Z → Prop) (active : M → ℝ) (pic : O.Still M)
    (q : Cue M) (times : ℝ → Prop) : Prop :=
  ∀ (H : ℝ), 0 < H → times H →
  ∀ (K : Type) [Finite K] (A : K → Badges) (f : K → M → ℝ) (a : K → ℝ)
    (hv : ∀ k, O.valid (A k)), (∀ k, q.plays (A k) (f k) (a k)) →
    (O.score strip active pic q H A f a hv).Served

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
