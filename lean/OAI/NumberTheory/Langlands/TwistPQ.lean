module

public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsMotion
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.Twist

/-! # Twist-PerfectQP for the standard atlas -/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr.Ac
open Space

variable {k : Type} [Field k] {G X : Space k} [Gr G]

structure TwistsPQ (a : Ac G X) : Prop where
  pq : PerfectQP X
  twist {B P T : Space k} [Zariski P] [Zariski T]
    {c : Ac G P} {f : P ⟶ B} {q : T ⟶ B} {t : P ×ₛ X ⟶ T} :
    c.IsTwist a f q t → PerfectQP B → PerfectQP T

end OAI.NumberTheory.Langlands.AG.Gr.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
open AG

class TwistPQAPI (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (n : ℕ) (E : Type) [Finite E] : Prop where
  law (σ : Equiv.Perm E) (w : List (Step n E)) {l u : ℕ} (hl : 0 < l)
    (hu : Room w l u) (pos : 0 < (u : ℕ∞)) :
    (actStd p k σ w hu pos).TwistsPQ

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
