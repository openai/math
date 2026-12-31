module

public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.AG.EO.Basic
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-!
# A supported operation from a smaller branch

In applications the smaller branch can be induced by a smaller
compact marked support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket
open AG Space CategoryTheory palette

variable {k : Type} [Field k] {X Z : Space k} {G : GD X}
  {f : Z ⟶ X}

/-- An equivariant closed immersion into the branch. -/
structure Subbranch (F : G.Action f) where
  W : Space k
  i : W ⟶ Z
  closed : ClosedImm i
  act : G.Action (i ≫ f)
  equivariant : act.Equivariant F G.refl i

namespace Subbranch

variable {F : G.Action f} (S : Subbranch F)

abbrev proj := S.i ≫ f

variable (w : Wrap f)

abbrev mark := S.i ≫ w.mark

lemma comm : S.mark w ≫ palette.proj f Unit = S.proj := by
  unfold mark
  rw [Category.assoc, w.comm]

/-- Smaller marked locus in the full palette. -/
def patch : Set (palette f Unit).Pt := Set.range (ptMap (S.mark w))

def embark : S.W ⟶ locus (S.patch w) :=
  locus.lift _ (Set.mem_range_self)

lemma over : S.embark w ≫ locus.incl _ = S.mark w := rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k]

def focus (x : Op S.proj) : Op (locus.incl (S.patch w)) :=
  (x.pick (S.comm w)).post _ (S.over w)

def enlarge (x : Op S.proj) : Op f :=
  x.post S.i rfl

end Subbranch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket

end
