module

public import OAI.NumberTheory.Langlands.AG.RatFin

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory

public class LensDimAPI (k : Type) [Field k] : Prop where
  lift {X Y : Space k} {f : X ⟶ Y} {d : ℤ}
    (hx : Charted X) (hy : Charted Y) (hd : DimLE Y d)
    (hf : PQPProper f) (hn : RatFin f) : DimLE X d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
