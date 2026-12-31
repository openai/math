module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.RecipeSpec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

/-! # Side theorems: literal sealing recipe -/

variable {B : SealBase} {m : Seal.Mode}

theorem recipe_exists (B : SealBase) (m : Seal.Mode) :
    ∃ (S : DGCat.{0}) (_ : Stable S) (x : Diag B.K S) (p : Enh S B.T),
      Nonempty (Recipe B m x p) := by
  have := DG.moritaLaw
  exact make B m

theorem recipe_works (c : ∀ i, m.Complete (B.price i)) {S : DGCat.{0}} [Stable S]
    {x : Diag B.K S} {p : Enh S B.T} (r : Recipe B m x p) :
    p.comp x = B.eval ∧
      ∃ Q, Seal.Spec ({ S := S, gen := x, test := p, price := Q } : Seal B) m := by
  have := DG.strictifyLaw
  exact ⟨r.eqn,solved c r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
