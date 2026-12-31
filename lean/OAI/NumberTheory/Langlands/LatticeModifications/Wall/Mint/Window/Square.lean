module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel

/-! # Squares of windows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open _root_.CategoryTheory AG Space Counter

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {σ τ : Type} [Finite σ] {P : Counter S σ} {Q : Counter T τ} {X Y : Node G.k}

/-- The roof underlying a price comparison should also admit a lift into
the roof between the nodes; the resulting triangles compare by transforms. -/
def Window.Square (w : Window X P) (v : Window Y Q) (c : Y.Roof X) (f : P.Map Q) : Prop :=
  ∃ r, f.Tunnel r ∧
    ∃ (g : r.U ⟶ c.U) (m : GD.Map r.gd c.domain.gd g),
      Nonempty (GD.Transform (m.trans c.forget.map) (r.forget.trans v.map)) ∧
      Nonempty (GD.Transform (m.trans c.leg.map) (r.map.trans w.map))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
