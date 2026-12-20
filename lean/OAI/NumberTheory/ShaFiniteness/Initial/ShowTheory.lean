module

public import OAI.NumberTheory.ShaFiniteness.Initial.Show
public import OAI.NumberTheory.ShaFiniteness.FS.Tie

/-!
# Interface: constructing the initial tie

Given the conditions on a real square specified in `Show`, we have
the tie axioms at the dense level, enabling the construction of an FS.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness

class ShowTheory [TapeTheory] : Prop where
  dense {D : Script} {S : Square D} (h : S.Show) :
    S.Dense (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s)

end OAI.NumberTheory.ShaFiniteness
