module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

/-!
# Imprint comparison predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {σ : Type} {L : Lab σ} {A : Scene L} {d : Direction L}

namespace Scene.Passbook

/-- The new logbook `q` is valid and sold at par, reissuing the
same wages as `p`. Only says this for **eligible** scripts,
since off-eligibility issues can be spurious. -/
structure Reprints (q p : A.Passbook d) (m : Seal.Mode) (n : ℕ) : Prop where
  valid : q.Valid m n
  sold : A.SoldAt m q.till.home d.old q.seed 1
  same : ∀ {s}, d.Eligible s → q.issue m s = p.issue m s

end Scene.Passbook
end OAI.NumberTheory.Langlands.LatticeModifications
