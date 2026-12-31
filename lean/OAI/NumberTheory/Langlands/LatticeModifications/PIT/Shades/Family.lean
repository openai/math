module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Duplex

/-!
# A family of shades comparing two rate systems
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I D : Type} {M : Machine I}

/-- Unsound defaults allowed at exceptional years. -/
abbrev Shades (p q : Lamps M) := ∀ i, Lamp.Shade (p i) (q i)

namespace Shades

variable {p q : Lamps M} (S : Shades p q) (s : Station I)

def Sound : Prop := ∀ᶠ i in s.U.f, (S i).Sound

/-- Strong comparison of plates. -/
def Matches (P : Plate p) (Q : Plate q) :=
  ∀ᶠ i in s.U.f, ∀ A, (S i).Matches (P i A) (Q i A)

/-- Wide and narrow systems agree: use the same plates, via lift. -/
structure Agrees (d : Duplex p D) (e : Duplex q D) : Prop where
  sound : S.Sound s
  zone : d.zone = e.zone
  cuts (a c) : S.Matches s (d.cut a c) (e.cut a c)

end Shades
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
