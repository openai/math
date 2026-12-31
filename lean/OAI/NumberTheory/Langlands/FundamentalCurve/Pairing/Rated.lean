module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Patterns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Engraves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ticket

/-! # Panel rating interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)

/-- Harmonic sections represented by single-word tags on this panel. -/
def Inscribed (h : K.V n →ₗ[ℝ] Γₘ U.family.O) : Prop :=
  ∀ v, F.Engraves m v (U.family.atO h X v)

/-- Patterns and tickets exist, matching the tallies on aligned pairs. -/
structure Ticketed (h : K.V n →ₗ[ℝ] Γₘ U.family.O) : Prop where
  patterns : U.family.HasPatterns h
  any (t p) : ∃ δ, Ticket U X F ((U.family.pattern h t).app X) p δ
  tally {t p δ} : Tallies U X F m t p δ → Ticket U X F ((U.family.pattern h t).app X) p δ

/-- Panel valuation interface. -/
structure Rated : Prop where
  pb (x : X.base.unop) : x ∈ (U.dec X).pb
  engraving {v} {s t : (U.dec X).O} : F.Engraves m v s → F.Engraves m v t → s = t
  well : TalliesWell U X F m
  ticket {h} : (∀ Y, Nonempty (Y ⟶ X)) → Inscribed U X F m h → Ticketed U X F m h
  pays (u : ℕ → (U.dec X).Merˣ) :
    ∃ f : X ⟶ X, (U.dec X).DOk ((U.family.hom f).dSeq (fun i => Trop.prin k (u i)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
