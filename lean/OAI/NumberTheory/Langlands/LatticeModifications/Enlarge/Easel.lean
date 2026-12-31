module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Easel.GessoInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Stamp

/-!
# Easel gives a stamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

namespace Easel

variable {I ι : Type} {G : Gesso I ι} (E : Easel G) [Serre.Available.{0}]

abbrev stamp : Stamp G.studio where
  heart := E.larger.heart
  ink := E.ink
  seed := E.larger.seed
  inc := E.enter
  roll := E.larger.studio.roll

theorem good (h : G.Bounded) (w : E.Works) : E.stamp.Good 1 where
  pos := zero_lt_one
  exact := E.ink_scales.exact
  mass := E.ink_scales.len_mul
  cover x := ⟨x,rfl⟩
  agrees := ⟨E.matchesOld h w⟩
  live l := l
  natural := E.natural h w

end Easel

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
