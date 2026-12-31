module

public import OAI.NumberTheory.Langlands.Active.TensorActive
public import OAI.Probability.Langlands.Amal.Pins

/-!
# Reading active operators

Default convention: a color operator acts on the unit, and acts on any
plain wire `X` by wrapping through `1 ⊗ X`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pins

open Probability.Langlands

open scoped Ac

variable {A C : Ac.{0}} [Tensor A] {F : AF A C} {Λ : Type}

def spread (T : Active F) (a : Mor (F (tUnit A)) (F (tUnit A))) (X : A) : Mor (F X) (F X) :=
  F.map (tLUnit X).inv ≫ₐ T.wr a X ≫ₐ F.map (tLUnit X).hom

def play (T : Active F) (a : Λ → Mor (F (tUnit A)) (F (tUnit A)))
    {ι : Type} [Fintype ι] (w : ι → List Λ) {X Y : A} (f : ι → Mor X Y) : Mor (F X) (F Y) :=
  ∑ i, spread T ((⟨_,a⟩ : Amal.Tuple Λ C).word (w i)) X ≫ₐ F.map (f i)

end OAI.NumberTheory.Langlands.LatticeModifications.Pins
