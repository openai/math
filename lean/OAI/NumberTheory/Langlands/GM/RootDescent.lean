module

public import OAI.NumberTheory.Langlands.Placed
public import OAI.NumberTheory.Langlands.GM.Stable
public import OAI.NumberTheory.Langlands.GM.NF
public import OAI.NumberTheory.Langlands.GM.Lie

/-!
# Descent via root theory
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

/-- Input for character descent (no semisimplicity condition on x). -/
def RootDescent : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Gl n ℂ)} {B : Subfield ℂ},
    Placed G → Royal G → NF B → Stable B G →
    ∃ E, NF E ∧ B ≤ E ∧
      (∀ V : FRep ℂ G, V.Algebraic → Model E V) ∧
      ∀ D : Subfield ℂ, E ≤ D →
        ∀ x : G, idComp ℂ G ⊔ Subgroup.zpowers x.val = G →
          (∀ V : FRep ℂ G, V.Algebraic → V.char x ∈ D) →
          ∃ y : G, Over D y.val ∧ ∀ V : FRep ℂ G, V.Algebraic → V.char x = V.char y

end OAI.NumberTheory.Langlands.GM
