module

public import OAI.NumberTheory.Langlands.Stock.Fuse
public import OAI.NumberTheory.Langlands.Stock.Pull

/-!
Restrict a fuse along passive base change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

namespace Fuse

variable {U : Store} {W} {V : Stock K U} (σ : W.Fuse V)
  {L : Ac} [Tensor L] (T : TFun L K)

theorem pre_wr {X Y : L} (f : W.arr (T X) (T Y)) (Z : L) :
    σ.map ((W.pull T).A.wr f Z) = (V.pull T).A.wr (σ.map f) Z := by
  have e := congrArg σ.map (W.pull_wr T f Z)
  rw [σ.map_seq,σ.map_seq,σ.passive,σ.passive,σ.map_wr,V.pull_wr] at e
  exact (V.F.map_isIso (T.mul X Z).hom_isIso).cancel_left.mp e.symm

def pull : (W.pull T).Fuse (V.pull T) where
  map {X Y} := σ.map (X := T X) (Y := T Y)
  map_seq {X Y Z} f g := σ.map_seq (X := T X) (Y := T Y) (Z := T Z) f g
  map_add {X Y} f g := σ.map_add (X := T X) (Y := T Y) f g
  passive f := σ.passive (T.map f)
  map_wr f Z := σ.pre_wr T f Z
  rank X := σ.rank (T X)

theorem pull_map {X Y : L} (f : W.arr (T X) (T Y)) :
    (σ.pull T).map f = σ.map f := rfl

end Fuse
end OAI.NumberTheory.Langlands.Stock
