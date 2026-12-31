module

public import OAI.NumberTheory.Langlands.LatticeModifications.Raw

/-!
# Homomorphisms of graded algebras

Paper 4: supplements to `Raw`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]

structure Graded.Hom (R S : Graded N G) where
  app (g) : Mor (R.v g) (S.v g)
  unit : R.unit.hom ≫ₐ app 0 = S.unit.hom
  mul {g h k} (e : g + h = k) :
    R.mul e ≫ₐ app k = app g ⊗ₐ app h ≫ₐ S.mul e

namespace Graded.Hom

variable {R S T : Graded N G}

theorem ext {f f' : R.Hom S} (h : ∀ g, f.app g = f'.app g) : f = f' := by
  cases f; cases f'
  congr
  exact funext h

def refl (R : Graded N G) : R.Hom R where
  app g := aid _
  unit := Mor.seq_aid _
  mul _ := by rw [Mor.seq_aid, tMap_aid, Mor.aid_seq]

def trans (f : R.Hom S) (g : S.Hom T) : R.Hom T where
  app i := f.app i ≫ₐ g.app i
  unit := by rw [← Mor.seq_assoc, f.unit, g.unit]
  mul _ := by
    rw [← Mor.seq_assoc, f.mul, Mor.seq_assoc, g.mul, ← Mor.seq_assoc, tMap_seq_tMap]

end Graded.Hom

end OAI.NumberTheory.Langlands.LatticeModifications
