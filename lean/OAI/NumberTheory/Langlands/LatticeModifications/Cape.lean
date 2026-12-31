module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ermine

/-!
# Width decorations and auxiliary factors of a center
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open MvPolynomial

namespace Regalia

variable {ι : Type} (p : Regalia ι) (g : MvPolynomial ι ℚ)

def fringe : Regalia ι := ⟨rename some g⟩

def weave : Regalia ι := ⟨p.poly * rename some g⟩


variable {A : Type*} [CommRing A] [Algebra ℚ A]

lemma fringe_normal (x : ι → A) (d) : (fringe g).normal x d = aeval x g := by
  unfold normal fringe
  rw [aeval_rename]
  rfl

lemma weave_normal (x : ι → A) (d) :
    (p.weave g).normal x d = p.normal x d * aeval x g := by
  rw [← fringe_normal g x d]
  exact map_mul _ _ _

end Regalia


namespace Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)
  (p : MvPolynomial c.profile.Leg ℚ) (e : c.profile.Aux → ℕ)

def tensor : MvPolynomial S.Panel ℚ :=
  aeval (c.lining X) p * ∏ a, X ⟨c.i, .inr a⟩ ^ e a

def train := Regalia.fringe (c.tensor p e)

def cape := c.ermine.weave (c.tensor p e)


lemma tensor_eval {A : Type*} [CommRing A] [Algebra ℚ A] (x : S.Panel → A) :
    aeval x (c.tensor p e) =
      aeval (c.lining x) p * ∏ a, x ⟨c.i,.inr a⟩ ^ e a := by
  simp only [tensor,map_mul,map_prod,map_pow,aeval_X]
  have ha : (aeval x).comp (aeval (c.lining (X (R:=ℚ)))) = aeval (c.lining x) := by
    ext i : 1
    simp only [AlgHom.comp_apply,aeval_X,lining]
    split <;> simp
  rw [← ha]; rfl

end Wall.Shape.Center
end OAI.NumberTheory.Langlands.LatticeModifications
