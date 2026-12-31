module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope

/-!
# Board authority

Amidst a healthy public authorization campaign, positive masks always
have imprint audiences and a working scope.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

lemma Board.agency [HaveLocale] [Bunker.EstateAPI l.ground]
    {B : Board} (basic : B.c.Basic)
    (reigns : B.g.Reigns) (vantage : B.g.Vantage) (proper : B.g.Proper) : Agency B l := by
  refine ⟨basic, reigns, vantage, proper, inferInstance, ?_, Clerk.scope_exists _⟩
  intro Ω pos
  have h := pos
  rw [Worth.mass, inf_idem] at h
  exact ⟨MeasureTheory.nonempty_of_measureReal_ne_zero h.ne',
    l.exists_imprint_average Ω _ pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
