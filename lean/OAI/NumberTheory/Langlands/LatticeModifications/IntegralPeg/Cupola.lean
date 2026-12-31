module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Column

/-! Coefficients in Dome (detection on the standard return fiber) -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)]

abbrev Coeff (Y X : Space k) := Op (@prod.fst _ _ X Y)

variable {X Y Z T : Space k}

def see (f : Z ⟶ X) (a : Coeff Y X) : Coeff Y Z :=
  a.base (prod.map_fst_pb f _).flip

lemma see_id (a : Coeff Y X) : see (𝟙 _) a = a := Op.base_id _

lemma see_comp (g : T ⟶ Z) (f : Z ⟶ X) (a : Coeff Y X) :
    see (g ≫ f) a = see g (see f a) := by rw [see,see,see,Op.base_base]; rfl

variable (k) (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (n : ℕ) (E : Type)

class Cupola : Prop where
  detect {σ : Equiv.Perm E} {w : List (Step n E)} {l : ℕ} (hl : 0 < l)
    {X Y : Space k} (py : BProper Y.toPt)
    {j : X ⟶ uAtlas p k σ w l}
    (s : IsPullback j X.toPt (bare p σ w l) (latSpace.stdHom ..)) :
    Function.Injective (see (Y := Y) j)

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
