module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet.Cofinal
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet.Sheltered
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bulletin

/-!
# Local rank report

Companion to the Pressure Gazette. Read on the same words and Lab.
See `JetRank` for the claims about jets and rank and consequences
(in particular: finite-depth slopes in absolute depths; equality
statements for small j in the ordinary case).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter PressureRoots

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    (w : Word l) (Λ : PressureRoots.Lab S p)

structure Report (J : Thresholds S p) : Prop where
  regular (a : PressureRoots.Lab.Trial Λ w) (R price) :
    (∃ b, ∀ᶠ x in a.U.sites _, price x ≤ b) → a.test.Regular a.U.f R price
  sheltered {I : Type} (r : Run I w) (U : UFrame I) (b : Bouquet r.station) :
    b.Ready U w.a → b.Sheltered U w.a b.facing ∧ b.Sheltered U w.a .joint
  jets (a : PressureRoots.Lab.Trial Λ w) (R) (b : Bouquet a.r.station) :
    b.Ready a.U w.a → b.Sheltered a.U w.a a.b →
    (b.ray w.a).JetLaw a.U (a.test.pressure a.U.f R)
  initial (a : PressureRoots.Lab.Trial Λ w) (R) (b : Bouquet a.r.station) :
    b.Ready a.U w.a → b.Sheltered a.U w.a a.b → b.Separated a.U w.a →
    ∀ j, b.Small a.U w.a J j →
    (b.ray w.a).Initial (a.test.pressure a.U.f R) j

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
