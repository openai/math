module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Copy
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel

/-!
# Dye compatibility with panel grabs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open Supply
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {R R' : Graded N Grade}

/-- Dye multiplicativity on supported grades. -/
structure Dye.Acts (f : Dye R R') (S : Tokens) : Prop where
  unit : R.unit.hom ≫ₐ f 0 = R'.unit.hom
  mul {g h k} (e : g+h=k) : Housed S g → Housed S h →
    R.mul e ≫ₐ f k = f g ⊗ₐ f h ≫ₐ R'.mul e

variable {J β : Type}

/-- Reink panel. -/
def Panel.dye (P : Panel R J β) (f : Dye R R') : Panel R' J β :=
  { P with spark := fun j d => f.spark (P.spark j d) }

lemma Capsule.panel_dye {n} (c : Capsule R n β) (f : Dye R R') :
    (c.dye f).panel = c.panel.dye f :=
  rfl

/-- Painting compatibility law. No panel quality needed. -/
class TintLaw : Prop where
  paste {N : Ac.{0}} [Tensor N] {R R' : Graded N Grade} {S} :
    R.Covers R' S → (pasteDye R R').Acts S
  grab {B : Bench} {R R' : Graded B.N Grade} {J β : Type}
    [Finite J] [Finite β] (P : Panel R J β) (f : Dye R R') (S)
    (d : β) (w : Finset J) :
    f.Acts S → (∀ j, P.word j ⊆ S) →
      (P.grab d w).arr ≫ₐ B.F.map (aid _ ⊗ₐ f _) = ((P.dye f).grab d w).arr

lemma Forge.Wheel.dye_box {I σ : Type} [Finite σ] {M : Machine I} {p : σ → Forge M}
    (x : Forge.Wheel p) {r : M.Revision} (f : ∀ i, Dye (M.R i) (r i)) (q) (a) :
    (x.dye f q).atlas.box a = x.atlas.box a :=
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
