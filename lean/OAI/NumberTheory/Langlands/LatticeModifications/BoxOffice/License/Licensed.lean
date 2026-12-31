module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Counter
public import OAI.NumberTheory.Langlands.LatticeModifications.License
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Treasury for a licensed station counter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Campaign

universe u

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [Serre.Available.{u}] {U : UFrame I}


variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {q : ∀ i, Vocalist R p (C i)} {g : Gears}
  {r : Station I l y} {P : Reserve} {tent : BoxTent S} {v : Viewport U} {T : Crystal.Tuning}

lemma BoxOffice.License.treasurer [U.CI]
    (h : (r.counter q g P v).License P tent T) {a} (va : r.Valid U a) :
    Treasurer r a v ((r.counter q g P v).surface a (h.valid va)) :=
  ⟨va,
    fundCriterion (Snapshot.completeThrough _) (((r.capsule (fun i => (q i).vox) g P a).book
      (h.valid va) v).book),
    h.upper va⟩

end OAI.NumberTheory.Langlands.LatticeModifications
